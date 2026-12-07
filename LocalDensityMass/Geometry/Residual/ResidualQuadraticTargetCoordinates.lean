import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalScheme
import LocalDensityMass.Foundations.FiniteGroups.FiniteSupport
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! COMPLETE canonical residual full/reduced coordinate declarations.
Only their import placement changes. No definition or proof is edited.
Later group/source-morphism consumers retain their import closures. -/
noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
    (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same V_j constructs its finite residue basis. -/
def residualQuadraticBasis (j : ℕ) :
    letI := L.residualModule D j
    Basis (Fin (Module.finrank κ (L.Residual D j))) κ (L.Residual D j) := by
  letI := L.residualModule D j
  letI := L.residual_finiteDimensional D j
  exact Module.finBasis κ (L.Residual D j)

/-- Coordinate ring for the full residual quadratic orthogonal target. -/
def residualQuadraticRing (j : ℕ) : Type u := by
  letI := L.residualModule D j
  exact QuadraticOrthogonal.Ring (L.residualQuadraticBasis D j) (L.residualQuadratic D j)

instance residualQuadraticRing_commRing (j : ℕ) : CommRing (L.residualQuadraticRing D j) := by
  letI := L.residualModule D j
  exact inferInstanceAs (CommRing (QuadraticOrthogonal.Ring
    (L.residualQuadraticBasis D j) (L.residualQuadratic D j)))

instance residualQuadraticRing_algebra (j : ℕ) : Algebra κ (L.residualQuadraticRing D j) := by
  letI := L.residualModule D j
  exact inferInstanceAs (Algebra κ (QuadraticOrthogonal.Ring
    (L.residualQuadraticBasis D j) (L.residualQuadratic D j)))

/-- The full quadratic target has finite type over κ. -/
theorem residualQuadraticRing_finiteType (j : ℕ) :
    Algebra.FiniteType κ (L.residualQuadraticRing D j) := by
  letI := L.residualModule D j
  exact QuadraticOrthogonal.finiteType (L.residualQuadraticBasis D j) (L.residualQuadratic D j)

/-- The target scheme, including zero residual spaces. -/
def residualQuadraticScheme (j : ℕ) : Scheme := Spec (CommRingCat.of (L.residualQuadraticRing D j))
def residualQuadraticProjection (j : ℕ) :
    L.residualQuadraticScheme D j ⟶ Spec (CommRingCat.of κ) :=
  Spec.map (CommRingCat.ofHom (algebraMap κ (L.residualQuadraticRing D j)))

theorem residualQuadraticProjection_locallyOfFiniteType (j : ℕ) :
    LocallyOfFiniteType (L.residualQuadraticProjection D j) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr (L.residualQuadraticRing_finiteType D j)

/-- Reduced H_i coordinate ring, from the same full quadratic equations. -/
abbrev residualReducedQuadraticRing (i : ℕ) :=
  L.residualQuadraticRing D i ⧸ nilradical (L.residualQuadraticRing D i)

/-- The whole quotient is actually reduced, without a reducedness certificate. -/
theorem residualReducedQuadraticRing_reduced (i : ℕ) :
    IsReduced (L.residualReducedQuadraticRing D i) := by
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- The coordinate quotient retains every coefficient. -/
def residualReducedQuadraticQuotient (i : ℕ) :
    L.residualQuadraticRing D i →ₐ[κ] L.residualReducedQuadraticRing D i :=
  Ideal.Quotient.mkₐ κ _

theorem residualReducedQuadraticRing_finiteType (i : ℕ) :
    Algebra.FiniteType κ (L.residualReducedQuadraticRing D i) := by
  letI := L.residualQuadraticRing_finiteType D i
  exact Algebra.FiniteType.of_surjective (L.residualReducedQuadraticQuotient D i)
    Ideal.Quotient.mk_surjective

def residualReducedQuadraticScheme (i : ℕ) : Scheme :=
  Spec (CommRingCat.of (L.residualReducedQuadraticRing D i))

def residualReducedQuadraticProjection (i : ℕ) :
    L.residualReducedQuadraticScheme D i ⟶ Spec (CommRingCat.of κ) :=
  Spec.map (CommRingCat.ofHom (algebraMap κ (L.residualReducedQuadraticRing D i)))

/-- Scheme inclusion from reduced H_i into the full target. -/
def residualReducedQuadraticInclusion (i : ℕ) :
    L.residualReducedQuadraticScheme D i ⟶ L.residualQuadraticScheme D i :=
  Spec.map (CommRingCat.ofHom (L.residualReducedQuadraticQuotient D i).toRingHom)

theorem residualReducedQuadraticInclusion_structure (i : ℕ) :
    L.residualReducedQuadraticInclusion D i ≫ L.residualQuadraticProjection D i =
      L.residualReducedQuadraticProjection D i := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

def residualReducedQuadraticInclusionOver (i : ℕ) :
    Over.mk (L.residualReducedQuadraticProjection D i) ⟶
      Over.mk (L.residualQuadraticProjection D i) :=
  Over.homMk (L.residualReducedQuadraticInclusion D i)
    (L.residualReducedQuadraticInclusion_structure D i)

end LocalDensityMass.BasedLattice
