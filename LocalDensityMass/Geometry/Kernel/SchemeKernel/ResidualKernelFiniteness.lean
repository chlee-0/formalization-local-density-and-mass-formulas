import LocalDensityMass.Foundations.FiniteGroups.AffineGeometricFiniteness
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosurePointLifts
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite
import LocalDensityMass.Geometry.Kernel.Quotients.ResidualKernelQuotient

/-! The component quotient controls the entire geometric
image of P in K. Whole coordinate finiteness retains nilpotent structure. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance kernelFiniteGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelFiniteGGroupAffine : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance kernelFiniteQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance kernelFiniteHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance kernelFinitePiHom : IsMonHom (L.identityRightInvariantProjection D m hm) := L.identityRightInvariantProjection_isMonHom D m hm
local instance kernelFiniteQHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance kernelFiniteGHom : IsMonHom (L.identityResidualMapToIdentity D m hm) := L.identityResidualMapToIdentity_isMonHom D m hm

local instance kernelFiniteAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelFiniteAmbientAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance kernelFiniteAmbientGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance kernelFiniteAmbientAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance kernelFiniteFullHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance kernelFinitePhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
local instance kernelFiniteFullGroup : GrpObj (L.residualKernelObject D m hm) := L.residualKernelGroup D m hm
local instance componentFinitePGroup : GrpObj (L.residualIdentityKernelObject D m hm) := L.residualIdentityKernelGroup D m hm
local instance kernelFiniteOwnInclusionHom : IsMonHom (L.residualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_isMonHom _
local instance kernelFiniteGInclusionHom : IsMonHom (L.identityKernelInclusion D m) := L.identityKernelInclusion_isMonHom D m
local instance kernelFiniteOwnInclusionMono : Mono (L.residualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_mono _
local instance kernelFiniteFullInclusionMono : Mono (L.residualKernelInclusion D m hm) := GroupSchemeKernel.inclusion_mono _
local instance kernelFiniteHInclusionHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D
local instance kernelFiniteHInclusionMono : Mono (L.residualIdentityInclusion D) := by
  letI := L.residualIdentityInclusion_open D
  exact Over.mono_of_mono_left _


local instance componentFiniteKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := L.quotientResidualIdentityKernelGroup D m hm
local instance componentFiniteUGroup : GrpObj (L.residualReducedKernelObject D m hm) := L.residualReducedKernelGroup D m hm
local instance componentFiniteNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance componentFiniteCGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance componentFiniteFullAffine : IsAffine (L.residualKernelObject D m hm).left := (L.residualKernel_geometry D m hm).1
local instance componentFiniteReducedGroup : GrpObj (AffineGroupReduction.object (L.residualKernelObject D m hm)) := L.residualReducedKernelGroup D m hm
local instance componentFiniteToFullHom : IsMonHom (L.residualIdentityKernelToFull D m hm) := L.residualIdentityKernelToFull_isMonHom D m hm
local instance componentFiniteReducedHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) := L.residualReducedKernelSourceInclusion_isMonHom D m hm
local instance componentFiniteComparisonHom : IsMonHom (L.residualIdentityKernelComparison D m hm) := L.residualIdentityKernelComparison_isMonHom D m hm
local instance componentFiniteCProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) := L.reducedKernelComponentProjection_isMonHom D m hm
local instance componentFiniteGInclusionMono : Mono (L.identityKernelInclusion D m) := by
  letI := L.identityKernelInclusion_open D m
  exact Over.mono_of_mono_left _

/-- Every reduced-global-section test has its full-kernel point lifted
uniquely to same U, with the true group law. -/
def residualKernelReducedPointHom (X : Over (NaiveOrthogonal.Base (A := κ)))
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)] :
    (X ⟶ L.residualIdentityKernelObject D m hm) →*
      (X ⟶ L.residualReducedKernelObject D m hm) :=
  (AffineGroupReduction.pointsMulEquiv (L.residualKernelObject D m hm) X).symm.toMonoidHom.comp
    (GroupSchemeKernel.pointHom (L.residualIdentityKernelToFull D m hm) X)

/-- The reduction lift retains the entire ambient triangle. -/
theorem residualKernelReducedPointHom_comp_inclusion
    (X : Over (NaiveOrthogonal.Base (A := κ))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p : X ⟶ L.residualIdentityKernelObject D m hm) :
    L.residualKernelReducedPointHom D m hm X p ≫ L.residualReducedKernelSourceInclusion D m hm =
      (p ≫ L.residualIdentityKernelInclusion D m hm) ≫ L.identityKernelInclusion D m := by
  have he := (AffineGroupReduction.pointsMulEquiv (L.residualKernelObject D m hm) X).apply_symm_apply
    (p ≫ L.residualIdentityKernelToFull D m hm)
  change (L.residualKernelReducedPointHom D m hm X p ≫ L.residualReducedKernelInclusion D m hm) =
    p ≫ L.residualIdentityKernelToFull D m hm at he
  change _ ≫ (L.residualReducedKernelInclusion D m hm ≫ L.residualKernelInclusion D m hm) = _
  rw [← Category.assoc,he,Category.assoc,L.residualIdentityKernelToFull_triangle,← Category.assoc]

/-- Equal U component values force equal whole comparison
values on every reduced-global-section test, by U0 lifts. -/
theorem residualKernelComparison_of_component
    (X : Over (NaiveOrthogonal.Base (A := κ))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p q : X ⟶ L.residualIdentityKernelObject D m hm)
    (h : L.residualKernelReducedPointHom D m hm X p ≫ L.reducedKernelComponentProjection D m hm =
      L.residualKernelReducedPointHom D m hm X q ≫ L.reducedKernelComponentProjection D m hm) :
    p ≫ L.residualIdentityKernelComparison D m hm = q ≫ L.residualIdentityKernelComparison D m hm := by
  let r := L.residualKernelReducedPointHom D m hm X
  let u := (r p)⁻¹ * r q
  have hu : u ≫ L.reducedKernelComponentProjection D m hm = 1 := by
    change (GroupSchemeKernel.pointHom (L.reducedKernelComponentProjection D m hm) X) ((r p)⁻¹ * r q) = 1
    rw [map_mul,map_inv]
    change (_ ≫ _)⁻¹ * (_ ≫ _) = 1
    rw [h,inv_mul_cancel]
  obtain ⟨v,hv,_⟩ := L.reducedKernelIdentity_allScheme_factor D m hm X u hu
  have hd : p⁻¹ * q = v ≫ L.residualIdentityKernelU0Inclusion D m hm := by
    apply (cancel_mono (L.residualIdentityKernelInclusion D m hm)).mp
    apply (cancel_mono (L.identityKernelInclusion D m)).mp
    calc
      _ = r (p⁻¹*q) ≫ L.residualReducedKernelSourceInclusion D m hm :=
        (L.residualKernelReducedPointHom_comp_inclusion D m hm X (p⁻¹*q)).symm
      _ = u ≫ L.residualReducedKernelSourceInclusion D m hm := by rw [map_mul,map_inv]
      _ = (v ≫ L.reducedKernelIdentityInclusion D m hm) ≫ L.residualReducedKernelSourceInclusion D m hm := by rw [hv]
      _ = _ := by rw [Category.assoc,← L.reducedKernelIdentityToIdentity_triangle D m hm,
        ← Category.assoc,← L.residualIdentityKernelU0Inclusion_comp_inclusion D m hm]
                  simp only [Category.assoc]
  have hk : (v ≫ L.residualIdentityKernelU0Inclusion D m hm) ≫
      L.residualIdentityKernelComparison D m hm = 1 := by
    change (v ≫ ((L.residualIdentityKernelU0Iso D m hm).hom ≫ GroupSchemeKernel.inclusion _)) ≫ _ = _
    rw [Category.assoc,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one,MonObj.comp_one]
  have he : (p ≫ L.residualIdentityKernelComparison D m hm)⁻¹ *
      (q ≫ L.residualIdentityKernelComparison D m hm) = 1 := by
    change ((GroupSchemeKernel.pointHom (L.residualIdentityKernelComparison D m hm) X) p)⁻¹ *
      (GroupSchemeKernel.pointHom (L.residualIdentityKernelComparison D m hm) X) q = 1
    rw [← map_inv,← map_mul]
    change (p⁻¹*q) ≫ _ = 1
    rw [hd,hk]
  exact inv_mul_eq_one.mp he

/-- The U component target is finite on closure-valued points, from
its finite coordinate algebra rather than a component-finiteness input. -/
theorem reducedKernelComponentClosurePoints_finite :
    Finite (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) := by
  let B := L.reducedKernelComponentInvariantAlgebra D m hm
  letI : Module.Finite κ B := (L.reducedKernelComponentInvariant_finiteEtale D m hm).1
  letI : Finite (B →ₐ[κ] AlgebraicClosure κ) := inferInstance
  exact Finite.of_injective (AffineEtaleReduction.coordinates B)
    (AffineEtaleReduction.coordinatesEquiv B).injective

/-- Every closure-valued K point is controlled by a finite component value, via scheme-surjectivity and U0 differences. -/
theorem quotientResidualIdentityKernelClosurePoints_finite :
    Finite (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.quotientResidualIdentityKernelObject D m hm) := by
  let X := AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (AlgebraicClosure κ))))
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing X) := inferInstance
  letI := (L.residualIdentityKernel_geometry D m hm).1
  letI := (L.residualIdentityKernel_geometry D m hm).2
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).1
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).2
  letI := (L.residualIdentityKernelComparison_fppf D m hm).2.1
  letI := L.reducedKernelComponentClosurePoints_finite D m hm
  exact AffineGeometricFinite.finite_of_finite_labels
    (fun p : X ⟶ L.residualIdentityKernelObject D m hm => p ≫ L.residualIdentityKernelComparison D m hm)
    (AffineGeometricFinite.closure_points_surjective (L.residualIdentityKernelComparison D m hm))
    (fun p => L.residualKernelReducedPointHom D m hm X p ≫ L.reducedKernelComponentProjection D m hm)
    (L.residualKernelComparison_of_component D m hm X)

/-- The whole K coordinate algebra is finite, including nilpotents. -/
theorem quotientResidualIdentityKernel_global_finite :
    Module.Finite κ (NaiveOrthogonal.globalRing (L.quotientResidualIdentityKernelObject D m hm)) := by
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).1
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).2
  letI := L.quotientResidualIdentityKernelClosurePoints_finite D m hm
  exact AffineGeometricFinite.global_finite_of_finite_closure_points _

/-- Same whole nonreduced quotient kernel is a finite kappa scheme. -/
theorem quotientResidualIdentityKernel_finite :
    IsFinite (L.quotientResidualIdentityKernelObject D m hm).hom := by
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).1
  letI := L.quotientResidualIdentityKernel_global_finite D m hm
  exact AffineGeometricFinite.scheme_finite_of_global_finite _

/-- Every receiving field retains finite whole kernels and coordinates. -/
theorem quotientResidualIdentityKernel_field_finite (E : Type u) [Field E] [Algebra κ E] :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)
    IsFinite (T.obj (L.quotientResidualIdentityKernelObject D m hm)).hom ∧
      Module.Finite E (NaiveOrthogonal.globalRing (T.obj (L.quotientResidualIdentityKernelObject D m hm))) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)
  letI : IsFinite (T.obj (L.quotientResidualIdentityKernelObject D m hm)).hom :=
    by
      letI := L.quotientResidualIdentityKernel_finite D m hm
      change IsFinite (pullback.snd _ _)
      infer_instance
  exact ⟨inferInstance,ComponentAffine.finiteScheme_globalFinite _⟩

end LocalDensityMass.BasedLattice
