import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldPointFamilies
import LocalDensityMass.Foundations.Representations.GeometricTwoGroupFixedVectors
import LocalDensityMass.Geometry.Residual.ResidualClosedRepresentation

noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance affineFixedSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance affineFixedSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance affineFixedSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
variable (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]

/-- The same finite coordinate representation has a full common fixed
vector whenever nonzero; its zero-dimensional case is explicitly retained. -/
theorem reducedKernelCoordinateRepresentation_fixed_or_zero :
    Subsingleton (K ⊗[κ] L.reducedKernelCoordinateSpace D m hm) ∨
      ∃ v : K ⊗[κ] L.reducedKernelCoordinateSpace D m hm, v ≠ 0 ∧
        ∀ g, L.reducedKernelCoordinateRepresentation D m hm K g v = v := by
  classical
  let V := K ⊗[κ] L.reducedKernelCoordinateSpace D m hm
  letI : Module.Finite κ (L.reducedKernelCoordinateSpace D m hm) :=
    L.reducedKernelCoordinateSpace_finite D m hm
  letI : Module.Finite K V := inferInstance
  by_cases h : Subsingleton V
  · exact Or.inl h
  · letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp h
    exact Or.inr (L.reducedKernelGeometricRepresentation_common_fixed D m hm K
      (L.reducedKernelCoordinateRepresentation D m hm K))
end LocalDensityMass.BasedLattice
