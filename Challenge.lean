module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace InverseGalois

structure GaloisRealization.{u, v} (K : Type u) (G : Type v) [Field K] [Group G] where
  L : Type u
  to_field : Field L
  to_algebra : Algebra K L
  to_isGalois : IsGalois K L
  iso : G ≃* (L ≃ₐ[K] L)

/-- Say a group `G` is realizable over a field `K` if it is isomorphic to the Galois group of a
Galois extension of `K`. -/
class IsRealizable (K G : Type*) [Field K] [Group G] where
  exists_realization : Nonempty (GaloisRealization K G)

/-- Every finite cyclic group is realizable over `ℚ`. -/
theorem inverse_galois_problem.variants.cyclic
    {G : Type*} [Fintype G] [Group G] [IsCyclic G] :
    IsRealizable ℚ G := by
  sorry

/-- Every finite abelian group is realizable over `ℚ`. -/
theorem inverse_galois_problem.variants.abelian
    {G : Type*} [Fintype G] [CommGroup G] :
    IsRealizable ℚ G := by
  sorry

end InverseGalois
