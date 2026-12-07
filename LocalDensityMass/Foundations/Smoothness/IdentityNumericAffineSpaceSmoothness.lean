import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IdentityOwnAffineSpaceCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.UIdentityDimensionCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.ResidualKernelNumericDimensionSmoothness

/-! U0 affine space with the manuscript's numerical d-dim H.
Whole-kernel dimension addition and canonical reduction precede subtraction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
include Smoothness

/-- Whole-kernel data, then canonical reduction and U0 inclusion.
The bound proves that the natural dimension subtraction has no truncation loss. -/
theorem u0_numeric_dimension_data_of_smoothness :
    ∃ t : ℕ, topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left =
      (t : WithBot ENat) ∧
      (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) ≤ n * (n - 1) / 2 ∧
      t = n * (n - 1) / 2 - (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) := by
  obtain ⟨t,ht,hb,hs⟩ := L.residualKernel_numeric_dimension_data_of_smoothness D m hm
    (AlgebraicClosure κ) Smoothness
  have hU : topologicalKrullDim (L.residualReducedKernelObject D m hm).left =
      topologicalKrullDim (L.residualKernelObject D m hm).left :=
    (L.residualKernelReductionIsoOfSmoothness D m hm (AlgebraicClosure κ) Smoothness).inv.left.homeomorph.isHomeomorph.topologicalKrullDim_eq _
  exact ⟨t,(L.reducedKernelIdentity_dimension D m hm).trans (hU.trans ht),hb,hs⟩

theorem u0_numeric_dimension_formula_of_smoothness :
    topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left =
      ((n * (n - 1) / 2 - (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) : ℕ) : WithBot ENat) := by
  rw [L.reducedKernelIdentity_dimension D m hm]
  exact L.residualReducedKernel_dimension_formula_of_smoothness D m hm (AlgebraicClosure κ) Smoothness

/-- The dimension chosen internally by U0 is the manuscript's number. -/
theorem u0_ownAffineDimension_formula_of_smoothness :
    L.reducedKernelIdentityOwnAffineDimension D m hm =
      n * (n - 1) / 2 - (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) := by
  have h := (L.reducedKernelIdentity_ownAffineDimension_spec D m hm).symm.trans
    (L.u0_numeric_dimension_formula_of_smoothness D m hm Smoothness)
  exact_mod_cast h

/-- Same U0 affine-space Iso, with its proved numerical index equality.
This is a scheme/variety Iso. No group splitting is asserted. -/
def u0NumericAffineSpaceIsoOfSmoothness :
    L.reducedKernelIdentityObject D m hm ≅ FiniteAffineSpaceCoordinates.coordinateAlgebra κ
      (n * (n - 1) / 2 - (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2)) :=
  (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).trans
    (eqToIso (congrArg (FiniteAffineSpaceCoordinates.coordinateAlgebra κ)
      (L.u0_ownAffineDimension_formula_of_smoothness D m hm Smoothness)))

theorem u0_numericAffineSpaceIso_hom_of_smoothness :
    (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).hom =
      (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).hom ≫
        eqToHom (congrArg (FiniteAffineSpaceCoordinates.coordinateAlgebra κ)
          (L.u0_ownAffineDimension_formula_of_smoothness D m hm Smoothness)) := rfl

theorem u0_numericAffineSpaceIso_inv_of_smoothness :
    (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).inv =
      eqToHom ((congrArg (FiniteAffineSpaceCoordinates.coordinateAlgebra κ)
        (L.u0_ownAffineDimension_formula_of_smoothness D m hm Smoothness)).symm) ≫
          (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).inv := rfl

theorem u0_numericAffineSpaceIso_left_inverse_of_smoothness :
    (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).hom ≫
      (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).inv = 𝟙 _ :=
  (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).hom_inv_id

theorem u0_numericAffineSpaceIso_right_inverse_of_smoothness :
    (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).inv ≫
      (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).hom = 𝟙 _ :=
  (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).inv_hom_id

def u0NumericAffineSpaceBaseChangeIsoOfSmoothness
    {T : Scheme.{u}} (b : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    (Over.pullback b).obj (L.reducedKernelIdentityObject D m hm) ≅
      (Over.pullback b).obj (FiniteAffineSpaceCoordinates.coordinateAlgebra κ
        (n * (n - 1) / 2 - (∑ j : ↑(L.residualIndices D),
          L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2))) :=
  (Over.pullback b).mapIso (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness)

include m hm in
/-- Same dim H and dim G, including empty residual support and ranks0/1.
This is an affine-space dimension, not the physical volume exponent N. -/
theorem u0_numericAffineSpace_exponent_dimH_of_smoothness :
    (((n * (n - 1) / 2 - (∑ j : ↑(L.residualIndices D),
      L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) : ℕ) : WithBot ENat) +
      topologicalKrullDim (L.residualProductTarget D).left) =
        ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  obtain ⟨t,ht,hb,hs⟩ := L.u0_numeric_dimension_data_of_smoothness D m hm Smoothness
  have h := Nat.sub_add_cancel hb
  rw [L.residualProductTarget_dimension D]
  exact_mod_cast h
end LocalDensityMass.BasedLattice
