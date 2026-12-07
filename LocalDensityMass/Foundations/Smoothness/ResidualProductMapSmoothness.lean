import LocalDensityMass.Geometry.Residual.ResidualProductSmoothDescent
import LocalDensityMass.Geometry.Residual.ResidualProductSurjectivitySmoothness
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelUniversalSmoothness

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance f07Prop5aSourceGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance f07Prop5aTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance f07Prop5aPhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm

/-- Smoothness and surjectivity of the residual product map. The kernel assertion holds on every
scheme test, including nonaffine and nonreduced tests, with the U inclusion. -/
theorem residual_product_mapof_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Smooth (L.residualProductMap D m hm).left ∧
    Surjective (L.residualProductMap D m hm).left ∧
    ∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
      (g : X ⟶ L.componentResidueObject D m),
      g ≫ L.residualProductMap D m hm = 1 ↔
        ∃! u : X ⟶ L.residualReducedKernelObject D m hm,
          u ≫ L.residualReducedKernelSourceInclusion D m hm = g := by
  refine ⟨L.residualProduct_smooth_of_smoothness D m hm (AlgebraicClosure κ) Smoothness,
    L.residualProduct_surjective_of_smoothness D m hm Smoothness, ?_⟩
  intro X g
  constructor
  · exact L.residualReducedKernel_unique_lift_of_smoothness D m hm Smoothness X g
  · rintro ⟨u,hu,_⟩
    rw [← hu,Category.assoc,L.residualReducedKernelSourceInclusion_identity D m hm,
      MonObj.comp_one]

end LocalDensityMass.BasedLattice
