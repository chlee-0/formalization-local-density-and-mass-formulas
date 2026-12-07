import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelReductionSmoothness
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! The U is the whole phi kernel on every scheme test,
conditional on the smoothness/reduction comparison by the tangent-space criterion. -/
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
local instance f07UniversalKernelSourceGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance f07UniversalKernelTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance f07UniversalKernelPhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm

/-- The entire U inclusion represents the full unit equation on every scheme. -/
theorem residualReducedKernel_unique_lift_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (g : X ⟶ L.componentResidueObject D m)
    (hg : g ≫ L.residualProductMap D m hm = 1) :
    ∃! u : X ⟶ L.residualReducedKernelObject D m hm,
      u ≫ L.residualReducedKernelSourceInclusion D m hm = g := by
  let i := L.residualKernelReductionIsoOfSmoothness D m hm (AlgebraicClosure κ) Smoothness
  let k : X ⟶ L.residualKernelObject D m hm :=
    GroupSchemeKernel.lift (L.residualProductMap D m hm) g hg
  have hk : k ≫ L.residualKernelInclusion D m hm = g :=
    GroupSchemeKernel.lift_inclusion _ g hg
  have hi : i.inv = L.residualReducedKernelInclusion D m hm :=
    L.residualKernelReductionIso_inv_of_smoothness D m hm (AlgebraicClosure κ) Smoothness
  letI : IsClosedImmersion (L.residualReducedKernelSourceInclusion D m hm).left :=
    L.residualReducedKernelSourceInclusion_closed D m hm
  letI : Mono (L.residualReducedKernelSourceInclusion D m hm) := Over.mono_of_mono_left _
  have hki : (k ≫ i.hom) ≫ L.residualReducedKernelSourceInclusion D m hm = g := by
    change (k ≫ i.hom) ≫ (L.residualReducedKernelInclusion D m hm ≫
      L.residualKernelInclusion D m hm) = g
    rw [← hi,← Category.assoc,Category.assoc k,i.hom_inv_id,Category.comp_id]
    exact hk
  refine ⟨k ≫ i.hom, hki, ?_⟩
  intro u hu
  apply (cancel_mono (L.residualReducedKernelSourceInclusion D m hm)).mp
  exact hu.trans hki.symm

end LocalDensityMass.BasedLattice
