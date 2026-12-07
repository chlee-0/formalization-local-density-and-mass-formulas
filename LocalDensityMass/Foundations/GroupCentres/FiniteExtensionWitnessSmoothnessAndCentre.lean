import LocalDensityMass.Foundations.LatticeTheory.EvenIntegralWord
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityFiniteLangSmoothnessAndCentre

/-! Finite-extension lifting for the component-group theorem via an ordered even-class word,
reduction to the residue field, and a correction by the restricted group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance nativeFiniteLiftGGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance nativeFiniteLiftHAffine : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance nativeFiniteLiftHFT : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
local instance nativeFiniteLiftGAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance nativeFiniteLiftHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance nativeFiniteLiftPiGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance nativeFiniteLiftPiHGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance nativeFiniteLiftH0Group : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance nativeFiniteLiftG0Group : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance nativeFiniteLiftG0AffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance nativeFiniteLiftUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance nativeFiniteLiftPhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
local instance nativeFiniteLiftResidualProjectionHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D
local instance nativeFiniteLiftH0InclusionHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D
local instance nativeFiniteLiftG0InclusionHom : IsMonHom (L.identityKernelInclusion D m) := L.identityKernelInclusion_isMonHom D m
local instance nativeFiniteLiftRestrictedPhiHom : IsMonHom (L.identityResidualMapToIdentity D m hm) := L.identityResidualMapToIdentity_isMonHom D m hm

variable (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
local instance nativeFiniteLiftBitsDecidable : DecidableEq (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) := Classical.decEq _
local instance nativeFiniteLiftBitsGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
  (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup

variable (E : Type u) [Field E] [Algebra κ E]

def evenResidueWordFieldPoint
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    AffineEtaleReduction.affine (A := κ) E ⟶ L.componentResidueObject D m :=
  AffineEtaleReduction.affineMap (Algebra.ofId κ E) ≫ L.evenResidueWordPoint D m b

theorem evenResidueWordFieldPoint_component
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    L.evenResidueWordFieldPoint D m E b ≫ L.residueComponentGroupMap D m =
      FiniteFunctionGroup.evaluationFieldHom (k := κ) (E := E) b ≫ L.componentDicksonSection D m hm := by
  change (AffineEtaleReduction.affineMap (Algebra.ofId κ E) ≫ L.evenResidueWordPoint D m b) ≫ _ = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun p => AffineEtaleReduction.affineMap (Algebra.ofId κ E) ≫ p)
      ((L.evenResidueWordPoint_component D m hm b).trans
        (L.componentDicksonSection_value D m hm b).symm)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun p => p ≫ L.componentDicksonSection D m hm)
          ((AffineEtaleReduction.affineMap_comp (Pi.evalAlgHom κ (fun _ => κ) b)
            (Algebra.ofId κ E)).symm.trans
              (FiniteFunctionGroup.evaluationFieldHom_value (k := κ) (E := E) b).symm))))

include Smoothness in
/-- The initial lift is the literal reduction of the ordered EVEN A-word,
not an opaque witness from ambient component coverage. -/
theorem residual_field_even_word_component_lift_of_smoothness
    (y : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualProductTarget D) :
    ∃ b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)),
      (L.evenResidueWordFieldPoint D m E b ≫ L.residualProductMap D m hm) ≫
        L.residualComponentProjection D = y ≫ L.residualComponentProjection D := by
  let q := L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness
  let s := L.componentDicksonSection D m hm
  let p := L.ambientComponentsToResidual D m hm
  obtain ⟨b,hb⟩ := FiniteFunctionGroup.evaluationFieldHom_surjective
    ((y ≫ L.residualComponentProjection D) ≫ q.inv)
  have hright : (q.inv ≫ s) ≫ p = 𝟙 _ :=
    L.componentSequenceSection_right_of_smoothness D m hm Smoothness
  refine ⟨b,?_⟩
  calc
    _ = L.evenResidueWordFieldPoint D m E b ≫
        (L.residualProductMap D m hm ≫ L.residualComponentProjection D) := Category.assoc _ _ _
    _ = L.evenResidueWordFieldPoint D m E b ≫
        (L.residueComponentGroupMap D m ≫ p) :=
      congrArg (fun f => L.evenResidueWordFieldPoint D m E b ≫ f)
        (L.ambientComponentsToResidual_triangle D m hm).symm
    _ = (L.evenResidueWordFieldPoint D m E b ≫
        L.residueComponentGroupMap D m) ≫ p := (Category.assoc _ _ _).symm
    _ = (FiniteFunctionGroup.evaluationFieldHom (k := κ) (E := E) b ≫ s) ≫ p :=
      congrArg (fun f => f ≫ p) (L.evenResidueWordFieldPoint_component D m hm E b)
    _ = (((y ≫ L.residualComponentProjection D) ≫ q.inv) ≫ s) ≫ p :=
      congrArg (fun f => (f ≫ s) ≫ p) hb
    _ = (y ≫ L.residualComponentProjection D) ≫ ((q.inv ≫ s) ≫ p) :=
      (congrArg (fun f => f ≫ p)
        (Category.assoc (y ≫ L.residualComponentProjection D) q.inv s)).trans
          (Category.assoc (y ≫ L.residualComponentProjection D) (q.inv ≫ s) p)
    _ = (y ≫ L.residualComponentProjection D) ≫ 𝟙 _ :=
      congrArg (fun f => (y ≫ L.residualComponentProjection D) ≫ f) hright
    _ = y ≫ L.residualComponentProjection D := Category.comp_id _

include Smoothness ReductiveGroups in
/-- Finite-E witness: the even word reduction rbar,
left correction phi(rbar)^(-1)*y, and a G0(E) point give rbar*g0. -/
theorem special_fibre_finiteExtension_word_witness_of_smoothness_and_centre [FiniteDimensional κ E]
    (y : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualProductTarget D) :
    ∃ b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)),
    ∃ g0 : AffineEtaleReduction.affine (A := κ) E ⟶ L.identityKernelObject D m,
      (L.evenResidueWordFieldPoint D m E b ≫ L.residualProductMap D m hm) ≫
        L.residualComponentProjection D = y ≫ L.residualComponentProjection D ∧
      (L.evenResidueWordFieldPoint D m E b * (g0 ≫ L.identityKernelInclusion D m)) ≫
        L.residualProductMap D m hm = y := by
  let X := AffineEtaleReduction.affine (A := κ) E
  obtain ⟨b,hb⟩ := L.residual_field_even_word_component_lift_of_smoothness D m hm Smoothness E y
  let r := L.evenResidueWordFieldPoint D m E b
  let z : X ⟶ L.residualProductTarget D := (r ≫ L.residualProductMap D m hm)⁻¹ * y
  have hz : z ≫ L.residualComponentProjection D = 1 := by
    rw [show z = _ from rfl,MonObj.mul_comp,GrpObj.inv_comp,hb,inv_mul_cancel]
  obtain ⟨h0,hh0,_⟩ := ComponentGalois.identity_allScheme_factor (K := AlgebraicClosure κ)
    (L.residualProductTarget D) X z hz
  let h : X ⟶ L.residualIdentityObject D := h0
  have hh : h ≫ L.residualIdentityInclusion D = z := hh0
  obtain ⟨g,hg⟩ := L.component_quotientfinite_extension_surjective_of_smoothness_and_centre D m hm Smoothness ReductiveGroups E h
  refine ⟨b,g,hb,?_⟩
  change (r * (g ≫ L.identityKernelInclusion D m)) ≫ L.residualProductMap D m hm = y
  rw [MonObj.mul_comp,Category.assoc]
  change (r ≫ L.residualProductMap D m hm) * (g ≫ L.identityResidualMap D m hm) = y
  rw [← L.identityResidualMapToIdentity_triangle,← Category.assoc]
  change (r ≫ L.residualProductMap D m hm) *
    ((GroupSchemeKernel.pointHom (L.identityResidualMapToIdentity D m hm) X g) ≫ L.residualIdentityInclusion D) = y
  rw [hg,hh]
  exact mul_inv_cancel_left _ _

include Smoothness ReductiveGroups in
theorem special_fibre_finiteExtension_surjective_of_smoothness_and_centre [FiniteDimensional κ E] :
    Function.Surjective (GroupSchemeKernel.pointHom
      (L.residualProductMap D m hm) (AffineEtaleReduction.affine (A := κ) E)) := by
  intro y
  obtain ⟨b,g,hb,hg⟩ := L.special_fibre_finiteExtension_word_witness_of_smoothness_and_centre D m hm Smoothness ReductiveGroups E y
  exact ⟨L.evenResidueWordFieldPoint D m E b * (g ≫ L.identityKernelInclusion D m),hg⟩
end LocalDensityMass.BasedLattice
