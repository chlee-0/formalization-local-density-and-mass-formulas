import LocalDensityMass.Geometry.Residual.ResidualProductSmoothDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelBasic
import LocalDensityMass.Geometry.Kernel.IdentityComponent.GroupKernelGlobalDimension

/-! Same whole unit kernel, before reduction or identification with U.
Only the existing explicit the tangent-space criterion is classical input. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing MonoidalCategory
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
local instance : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance : IsMonHom (L.residualProductMap D m hm) :=
  L.residualProductMap_isMonHom D m hm

/-- Smoothness of the whole identity pullback of the phi. -/
theorem residualKernel_smooth_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    Smooth (L.residualKernelObject D m hm).hom := by
  let f := L.residualProductMap D m hm
  have hs : Smooth (GroupSchemeKernel.baseProjection f).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (GroupSchemeKernel.scheme_isPullback f)
      (L.residualProduct_smooth_of_smoothness D m hm K Smoothness)
  letI := hs
  have he : (GroupSchemeKernel.baseProjection f).left ≫
      (𝟙_ (Over (NaiveOrthogonal.Base (A := κ)))).hom =
      (GroupSchemeKernel.object f).hom := (GroupSchemeKernel.baseProjection f).w
  haveI : Smooth (𝟙_ (Over (NaiveOrthogonal.Base (A := κ)))).hom := by
    change Smooth (𝟙 (NaiveOrthogonal.Base (A := κ)))
    infer_instance
  change Smooth (GroupSchemeKernel.object f).hom
  rw [← he]
  infer_instance

/-- Global dimension addition for the same whole kernel, BEFORE reduction. -/
theorem residualKernel_dimension_add_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    topologicalKrullDim (L.componentResidueObject D m).left =
      topologicalKrullDim (L.residualProductTarget D).left +
      topologicalKrullDim (L.residualKernelObject D m hm).left := by
  letI : IsAffine (L.componentResidueObject D m).left :=
    (L.componentResidue_geometry D m).1
  letI : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
  letI : LocallyOfFiniteType (L.componentResidueObject D m).hom :=
    (L.componentResidue_geometry D m).2
  letI : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
  letI := L.residualProduct_smooth_of_smoothness D m hm K Smoothness
  exact GroupSchemeKernel.dimension_add (L.residualProductMap D m hm) inferInstance

/-- Finite nonnegative dimensions add before natural subtraction; no dimension certificate. -/
theorem residualKernel_nat_dimensions_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    ∃ g h t : ℕ,
      topologicalKrullDim (L.componentResidueObject D m).left = (g : WithBot ENat) ∧
      topologicalKrullDim (L.residualProductTarget D).left = (h : WithBot ENat) ∧
      topologicalKrullDim (L.residualKernelObject D m hm).left = (t : WithBot ENat) ∧
      g = h + t ∧ h ≤ g ∧ t = g - h := by
  letI : IsAffine (L.componentResidueObject D m).left :=
    (L.componentResidue_geometry D m).1
  letI : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
  letI : LocallyOfFiniteType (L.componentResidueObject D m).hom :=
    (L.componentResidue_geometry D m).2
  letI : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
  letI := L.residualProduct_smooth_of_smoothness D m hm K Smoothness
  exact GroupSchemeKernel.nat_dimension_sub (L.residualProductMap D m hm) inferInstance

end LocalDensityMass.BasedLattice
