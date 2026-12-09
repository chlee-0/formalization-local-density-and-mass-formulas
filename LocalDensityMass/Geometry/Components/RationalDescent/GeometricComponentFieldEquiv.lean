import LocalDensityMass.Geometry.Components.RationalDescent.FiniteEtaleComponentQuotient
import LocalDensityMass.Geometry.Components.RationalDescent.GeometricComponentFieldEquivalence
import LocalDensityMass.Foundations.FlatDescent.GeometricIdempotentBaseChange

/-! Extended geometric component classes are identified with same scheme component classes. Whole prime-map values and finite quotient topologies
are retained. Full arbitrary-kappa quotient formation remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]

/-- Prime space of the same source ring after further geometric extension. -/
abbrev extendedGeometricPrimeSpace : Type u :=
  letI := L.geometricComponentRingAlgebra D m
  PrimeSpectrum (E ⊗[AlgebraicClosure κ] L.geometricComponentRing D m)

abbrev extendedGeometricComponents : Type u :=
  ConnectedComponents (L.extendedGeometricPrimeSpace D m E)

/-- Source derives finite extended component quotient, without a certificate. -/
theorem extendedGeometricComponents_finite :
    Finite (L.extendedGeometricComponents D m E) := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_finiteType D m
  exact GeometricComponentField.extendedComponents_finite
    (k := AlgebraicClosure κ) (K := E) (R := L.geometricComponentRing D m)

/-- True entire component equivalence targets same geometric scheme classes. -/
def geometricComponentsFieldEquiv :
    L.extendedGeometricComponents D m E ≃ L.geometricComponents D m := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_finiteType D m
  exact (GeometricComponentField.equivalence
    (k := AlgebraicClosure κ) (K := E) (R := L.geometricComponentRing D m)).trans
      (ClopenComponents.homeoEquivalence (L.componentPrimeHomeomorph D m).symm)

/-- Every extended prime retains its exact class/projection. -/
theorem geometricComponentsFieldEquiv_prime
    (p : L.extendedGeometricPrimeSpace D m E) :
    letI := L.geometricComponentRingAlgebra D m
    L.geometricComponentsFieldEquiv D m E (ConnectedComponents.mk p) =
      L.geometricPrimeComponent D m
        (GeometricComponentField.primeMap (k := AlgebraicClosure κ) (K := E) p) := rfl

/-- Same equivalence is a true homeomorphism of finite component quotients. -/
def geometricComponentsFieldHomeomorph :
    L.extendedGeometricComponents D m E ≃ₜ L.geometricComponents D m := by
  letI := L.extendedGeometricComponents_finite D m E
  letI := L.geometricComponents_finite D m
  letI := connectedComponents_discrete (L.extendedGeometricPrimeSpace D m E)
  letI := connectedComponents_discrete (L.geometricFiber D m)
  exact ⟨L.geometricComponentsFieldEquiv D m E,
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩

/-- Exact old class equality is equivalent to equality of extended classes. -/
theorem geometricComponentsFieldEquiv_eq_iff
    (p q : L.extendedGeometricPrimeSpace D m E) :
    letI := L.geometricComponentRingAlgebra D m
    L.geometricPrimeComponent D m
        (GeometricComponentField.primeMap (k := AlgebraicClosure κ) (K := E) p) =
      L.geometricPrimeComponent D m
        (GeometricComponentField.primeMap (k := AlgebraicClosure κ) (K := E) q) ↔
      ConnectedComponents.mk p = ConnectedComponents.mk q := by
  letI := L.geometricComponentRingAlgebra D m
  rw [← geometricComponentsFieldEquiv_prime, ← geometricComponentsFieldEquiv_prime]
  exact (L.geometricComponentsFieldEquiv D m E).injective.eq_iff

end LocalDensityMass.BasedLattice
