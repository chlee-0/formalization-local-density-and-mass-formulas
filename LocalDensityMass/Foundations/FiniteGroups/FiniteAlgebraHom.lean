import Mathlib.RingTheory.FiniteType

/-! COMPLETE finite-generator evaluation proof, without unrelated
component scalar comparison imports. -/
noncomputable section
namespace LocalDensityMass.FiniteAffinePoints
universe u v

/-- A finite-type algebra has finitely many homomorphisms to a finite algebra:
evaluation on finite generators is injective. No reducedness is used. -/
theorem finiteAlgebraHom (k R T : Type u) [CommRing k] [CommRing R]
    [CommRing T] [Algebra k R] [Algebra k T] [Algebra.FiniteType k R] [Finite T] :
    Finite (R →ₐ[k] T) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let eval : (R →ₐ[k] T) → (s → T) := fun f a => f a
  apply Finite.of_injective eval
  intro f g h
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro a ha
  exact congrFun h ⟨a, ha⟩

end LocalDensityMass.FiniteAffinePoints
