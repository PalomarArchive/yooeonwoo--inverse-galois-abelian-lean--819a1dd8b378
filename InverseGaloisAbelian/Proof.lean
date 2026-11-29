module

public import InverseGaloisAbelian.Defs
import Mathlib

namespace InverseGalois

section Helpers

/-- Given a finite cyclic group `C` with generator `u`, and an element `g` of a group `G`
whose order divides `orderOf u`, there is a group homomorphism `C →* G` mapping `u` to `g`. -/
private lemma exists_hom_of_isCyclic_of_orderOf_dvd
    {C : Type*} [Group C] [Finite C] {G : Type*} [Group G]
    (u : C) (hu : ∀ x : C, x ∈ Subgroup.zpowers u)
    (g : G) (hdvd : orderOf g ∣ orderOf u) :
    ∃ ψ : C →* G, ψ u = g := by
  let fu : Multiplicative ℤ →* C := zpowersHom C u
  let fg : Multiplicative ℤ →* G := zpowersHom G g
  have hfu_surj : Function.Surjective fu := by
    intro x
    rcases hu x with ⟨n, rfl⟩
    exact ⟨Multiplicative.ofAdd n, rfl⟩
  have hker : fu.ker ≤ fg.ker := by
    intro k hk
    change fu k = 1 at hk
    change fg k = 1
    have h1 : u ^ (Multiplicative.toAdd k) = 1 := hk
    have h2 : (orderOf u : ℤ) ∣ Multiplicative.toAdd k := orderOf_dvd_iff_zpow_eq_one.mpr h1
    have h3 : (orderOf g : ℤ) ∣ Multiplicative.toAdd k :=
      (Int.ofNat_dvd.mpr hdvd).trans h2
    exact orderOf_dvd_iff_zpow_eq_one.mp h3
  let e : Multiplicative ℤ ⧸ fu.ker ≃* C :=
    QuotientGroup.quotientKerEquivOfSurjective fu hfu_surj
  let q : Multiplicative ℤ ⧸ fu.ker →* G :=
    QuotientGroup.lift fu.ker fg hker
  refine ⟨q.comp e.symm.toMonoidHom, ?_⟩
  have he : e (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))) = u := by
    change fu (Multiplicative.ofAdd (1 : ℤ)) = u
    simp [fu]
  have hsymm : e.symm u = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) :=
    e.symm_apply_eq.mpr he.symm
  change q (e.symm u) = g
  rw [hsymm]
  change fg (Multiplicative.ofAdd (1 : ℤ)) = g
  simp [fg]

/-- For a prime `p` with `Fintype.card G ∣ p - 1` and any element `g : G`, there exists a group
homomorphism `(ZMod p)ˣ →* G` whose range contains `g`. -/
private lemma exists_hom_zmod_units_containing
    {G : Type*} [Fintype G] [Group G] (p : ℕ) (hp : p.Prime)
    (hdvd : Fintype.card G ∣ p - 1) (g : G) :
    ∃ ψ : (ZMod p)ˣ →* G, g ∈ ψ.range := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_u : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord_dvd : orderOf g ∣ orderOf u := by
    rw [hord_u]
    exact (orderOf_dvd_card (x := g)).trans hdvd
  obtain ⟨ψ, hψ⟩ := exists_hom_of_isCyclic_of_orderOf_dvd u hu g hord_dvd
  exact ⟨ψ, u, hψ⟩

/-- For any finite abelian group `G` and any list `gs : List G`, there exists `N > 0` and a
group homomorphism `φ : (ZMod N)ˣ →* G` whose range contains every element of `gs`. -/
private lemma exists_zmod_units_hom_covering_list
    {G : Type*} [Fintype G] [CommGroup G] (gs : List G) :
    ∃ (N : ℕ) (_ : 0 < N) (φ : (ZMod N)ˣ →* G), ∀ x ∈ gs, x ∈ φ.range := by
  induction gs with
  | nil =>
    refine ⟨1, Nat.one_pos, 1, ?_⟩
    intro x hx
    nomatch hx
  | cons g rest ih =>
    obtain ⟨N₁, hN₁, φ₁, hφ₁⟩ := ih
    set m := Fintype.card G
    have hm_pos : 0 < m := Fintype.card_pos
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq N₁ (Nat.ne_of_gt hm_pos) (Nat.coprime_one_left m)
    have hcop : p.Coprime N₁ := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      exact absurd (Nat.le_of_dvd hN₁ hdvd) (not_le.mpr hp_gt)
    have hm_dvd : m ∣ p - 1 := by
      have h1 : 1 ≤ p := hp_prime.one_le
      exact (Nat.modEq_iff_dvd' h1).mp hp_mod.symm
    obtain ⟨ψ, u, hu⟩ := exists_hom_zmod_units_containing p hp_prime hm_dvd g
    let eRing : ZMod (p * N₁) ≃+* ZMod p × ZMod N₁ := ZMod.chineseRemainder hcop
    let e : (ZMod (p * N₁))ˣ ≃* (ZMod p)ˣ × (ZMod N₁)ˣ :=
      (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
    let φ : (ZMod (p * N₁))ˣ →* G :=
      { toFun := fun x => ψ (e x).1 * φ₁ (e x).2
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [map_mul, Prod.fst_mul, Prod.snd_mul]
          ac_rfl }
    refine ⟨p * N₁, Nat.mul_pos hp_prime.pos hN₁, φ, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · refine ⟨e.symm (u, 1), ?_⟩
      change ψ (e (e.symm (u, 1))).1 * φ₁ (e (e.symm (u, 1))).2 = x
      simp [hu]
    · obtain ⟨z, rfl⟩ := hφ₁ x hx_rest
      refine ⟨e.symm (1, z), ?_⟩
      change ψ (e (e.symm (1, z))).1 * φ₁ (e (e.symm (1, z))).2 = φ₁ z
      simp

end Helpers

/--
Every finite abelian group is realizable.
-/
public theorem inverse_galois_problem.variants.abelian
    {G : Type*} [Fintype G] [CommGroup G] :
    IsRealizable ℚ G := by
  obtain ⟨N, hN, φ, hφ_cov⟩ :=
    exists_zmod_units_hom_covering_list (G := G) Finset.univ.toList
  have hφ_surj : Function.Surjective φ := fun g =>
    hφ_cov g (Finset.mem_toList.mpr (Finset.mem_univ g))
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)⟩
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {N} ℚ K
  have hirr : Irreducible (Polynomial.cyclotomic N ℚ) := Polynomial.cyclotomic.irreducible_rat hN
  let eGal : (K ≃ₐ[ℚ] K) ≃* (ZMod N)ˣ := IsCyclotomicExtension.autEquivPow K hirr
  let Φ : (K ≃ₐ[ℚ] K) →* G := φ.comp eGal.toMonoidHom
  have hΦ_surj : Function.Surjective Φ := hφ_surj.comp eGal.surjective
  let H : Subgroup (K ≃ₐ[ℚ] K) := Φ.ker
  let e1 : (K ≃ₐ[ℚ] K) ⧸ H ≃* G := QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj
  let e2 : (K ≃ₐ[ℚ] K) ⧸ H ≃* (↥(IntermediateField.fixedField H) ≃ₐ[ℚ] ↥(IntermediateField.fixedField H)) :=
    IsGalois.normalAutEquivQuotient H
  exact ⟨⟨{
    L := ↥(IntermediateField.fixedField H)
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := IsGalois.of_fixedField_normal_subgroup H
    iso := e1.symm.trans e2
  }⟩⟩

/--
Every finite cyclic group is realizable.
-/
public theorem inverse_galois_problem.variants.cyclic
    {G : Type*} [Fintype G] [Group G] [IsCyclic G] :
    IsRealizable ℚ G := by
  let : CommGroup G := IsCyclic.commGroup
  exact inverse_galois_problem.variants.abelian

end InverseGalois
