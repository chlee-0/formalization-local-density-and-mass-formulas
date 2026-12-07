import LocalDensityMass.Geometry.Components.KernelComparison.ComponentExactnessSmoothnessAndCentre
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityFiniteLangCore
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientWholeKernelTrivialSmoothnessAndCentre
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] finiteLangGGroup finiteLangQGroup finiteLangNGroup finiteLangNAffineGroup finiteLangGAffine finiteLangQAffine finiteLangQFT finiteLangPiHom finiteLangNHom
local instance finiteLangHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance finiteLangqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance finiteLangPhiHom : IsMonHom (L.identityResidualMapToIdentity D m hm) := L.identityResidualMapToIdentity_isMonHom D m hm
variable (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

include Smoothness ReductiveGroups in
/-- Whole phi0 kernel is U0 on every scheme test. -/
theorem identityResidualKernel_unique_u0_lift_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityKernelObject D m)
    (hp : p ≫ L.identityResidualMapToIdentity D m hm = 1) :
    ∃! u : X ⟶ L.reducedKernelIdentityObject D m hm,
      u ≫ L.reducedKernelIdentityToIdentity D m hm = p := by
  have hq : (p ≫ L.identityRightInvariantProjection D m hm) ≫
      L.identityRightInvariantResidualIdentityFactor D m hm = 1 := by
    rw [Category.assoc,L.identityRightInvariantResidualIdentityFactor_source,hp]
  have hη := L.quotientWholeKernel_allScheme_eq_one_of_smoothness_and_centre D m hm Smoothness ReductiveGroups X
    (p ≫ L.identityRightInvariantProjection D m hm) hq
  exact L.identityRightInvariantKernel_unique_u0_lift D m hm X p hη

include Smoothness ReductiveGroups in
/-- No reducedness or global-lift premise is imposed on the test. -/
theorem identityResidual_allScheme_kernel_iff_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityKernelObject D m) :
    p ≫ L.identityResidualMapToIdentity D m hm = 1 ↔
      ∃! u : X ⟶ L.reducedKernelIdentityObject D m hm,
        u ≫ L.reducedKernelIdentityToIdentity D m hm = p := by
  constructor
  · exact L.identityResidualKernel_unique_u0_lift_of_smoothness_and_centre D m hm Smoothness ReductiveGroups X p
  · rintro ⟨u,rfl,_⟩
    have hi : L.reducedKernelIdentityToIdentity D m hm ≫
        L.identityResidualMapToIdentity D m hm = 1 := by
      rw [← L.identityRightInvariantResidualIdentityFactor_source D m hm,
        ← Category.assoc,L.identityRightInvariantProjection_subgroup_unit,MonObj.one_comp,MonObj.one_comp]
    rw [Category.assoc,hi,MonObj.comp_one]

variable (E : Type u) [Field E] [Fintype E] [Algebra κ E]
attribute [local instance] finiteLangFieldGGroup finiteLangFieldQGroup finiteLangRightN
  finiteLangTensorNGroup finiteLangFieldNGroup
local instance finiteLangFieldHGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).obj
      (L.residualIdentityObject D)) := Functor.grpObjObj

omit [Fintype E] in
theorem quotient_field_points_bijective_of_quotientIso
    (hq : IsIso (L.identityRightInvariantResidualIdentityFactor D m hm)) :
    Function.Bijective (GroupSchemeKernel.pointHom
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).map
        (L.identityRightInvariantResidualIdentityFactor D m hm))
      (AffineEtaleReduction.affine (A := E) E)) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)
  let f := T.map (L.identityRightInvariantResidualIdentityFactor D m hm)
  letI := hq
  letI : IsIso f := Functor.map_isIso _ _
  letI : IsMonHom f := inferInstance
  letI : IsMonHom (asIso f).hom := by change IsMonHom f; infer_instance
  exact (ScalarFiber.postIsoPoints (asIso f) (AffineEtaleReduction.affine (A := E) E)).bijective

include Smoothness ReductiveGroups in
omit [Fintype E] in
/-- Whole q group Iso gives its true receiving-field point bijection. -/
theorem quotient_field_points_bijective_of_smoothness_and_centre :
    Function.Bijective (GroupSchemeKernel.pointHom
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).map
        (L.identityRightInvariantResidualIdentityFactor D m hm))
      (AffineEtaleReduction.affine (A := E) E)) := by
  exact L.quotient_field_points_bijective_of_quotientIso D m hm E
    (L.quotientResidualIdentityFactor_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)


theorem identityResidual_finiteField_points_surjective_of_quotientIso
    (hq : IsIso (L.identityRightInvariantResidualIdentityFactor D m hm)) :
    Function.Surjective (GroupSchemeKernel.pointHom
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).map
        (L.identityResidualMapToIdentity D m hm)) (AffineEtaleReduction.affine (A := E) E)) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)
  intro y
  obtain ⟨x,hx⟩ := (L.quotient_field_points_bijective_of_quotientIso D m hm E hq).2 y
  obtain ⟨g,hg⟩ := L.identityProjection_finiteField_points_surjective D m hm E x
  refine ⟨g,?_⟩
  change g ≫ T.map (L.identityResidualMapToIdentity D m hm) = y
  change g ≫ T.map (L.identityRightInvariantProjection D m hm) = x at hg
  change x ≫ T.map (L.identityRightInvariantResidualIdentityFactor D m hm) = y at hx
  rw [← L.identityRightInvariantResidualIdentityFactor_source D m hm,T.map_comp,
    ← Category.assoc,hg,hx]

include Smoothness ReductiveGroups in
/-- Equation (5c) on the receiving-field scalar groups,
 for every finite extension of the residue field. -/
theorem identityResidual_finiteField_points_surjective_of_smoothness_and_centre :
    Function.Surjective (GroupSchemeKernel.pointHom
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).map
        (L.identityResidualMapToIdentity D m hm)) (AffineEtaleReduction.affine (A := E) E)) := by
  exact L.identityResidual_finiteField_points_surjective_of_quotientIso D m hm E
    (L.quotientResidualIdentityFactor_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)


theorem initial_identityResidual_finiteField_points_surjective_of_quotientIso
    (hq : IsIso (L.identityRightInvariantResidualIdentityFactor D m hm)) :
    Function.Surjective (GroupSchemeKernel.pointHom
      (L.identityResidualMapToIdentity D m hm) (AffineEtaleReduction.affine (A := κ) E)) := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) E
  let T := Over.pullback b
  let i := ConnectedOpenGroupImage.baseIso (k := E)
  change Function.Surjective (GroupSchemeKernel.pointHom
    (L.identityResidualMapToIdentity D m hm) (Over.mk b))
  intro y
  obtain ⟨g,hg⟩ := L.identityResidual_finiteField_points_surjective_of_quotientIso D m hm E hq
    (i.hom ≫ (ScalarFiber.pointsEquiv b (L.residualIdentityObject D)).symm y)
  change g ≫ T.map (L.identityResidualMapToIdentity D m hm) =
    i.hom ≫ (ScalarFiber.pointsEquiv b (L.residualIdentityObject D)).symm y at hg
  let z := i.inv ≫ g
  have hz : z ≫ T.map (L.identityResidualMapToIdentity D m hm) =
      (ScalarFiber.pointsEquiv b (L.residualIdentityObject D)).symm y := by
    rw [show z = i.inv ≫ g from rfl,Category.assoc,hg,Iso.inv_hom_id_assoc]
  refine ⟨ScalarFiber.pointsEquiv b (L.identityKernelObject D m) z,?_⟩
  have hn : ScalarFiber.pointsEquiv b (L.residualIdentityObject D)
      (z ≫ T.map (L.identityResidualMapToIdentity D m hm)) =
      ScalarFiber.pointsEquiv b (L.identityKernelObject D m) z ≫
        L.identityResidualMapToIdentity D m hm := by
    apply Over.OverMorphism.ext
    change (z.left ≫ (T.map (L.identityResidualMapToIdentity D m hm)).left) ≫
      pullback.fst (L.residualIdentityObject D).hom b =
        (z.left ≫ pullback.fst (L.identityKernelObject D m).hom b) ≫ _
    simp only [T,Category.assoc,Over.pullback_map_left,pullback.lift_fst]
  rw [hz,Equiv.apply_symm_apply] at hn
  exact hn.symm

include Smoothness ReductiveGroups in
/-- The same residue field restricted phi has surjective E-valued point hom
 for every finite receiving field. The scalar first projection is retained. -/
theorem initial_identityResidual_finiteField_points_surjective_of_smoothness_and_centre :
    Function.Surjective (GroupSchemeKernel.pointHom
      (L.identityResidualMapToIdentity D m hm) (AffineEtaleReduction.affine (A := κ) E)) := by
  exact L.initial_identityResidual_finiteField_points_surjective_of_quotientIso D m hm E
    (L.quotientResidualIdentityFactor_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)


omit [Fintype E] in
theorem component_quotientfinite_extension_surjective_of_quotientIso
    (hq : IsIso (L.identityRightInvariantResidualIdentityFactor D m hm)) [FiniteDimensional κ E] :
    Function.Surjective (GroupSchemeKernel.pointHom
      (L.identityResidualMapToIdentity D m hm) (AffineEtaleReduction.affine (A := κ) E)) := by
  letI : Finite E := Module.finite_of_finite κ (M := E)
  letI : Fintype E := Fintype.ofFinite E
  exact L.initial_identityResidual_finiteField_points_surjective_of_quotientIso D m hm E hq

include Smoothness ReductiveGroups in
omit [Fintype E] in
/-- Exact finite-extension quantification of equation (5c); the finite
 cardinal structure is constructed from the finite base and degree. -/
theorem component_quotientfinite_extension_surjective_of_smoothness_and_centre [FiniteDimensional κ E] :
    Function.Surjective (GroupSchemeKernel.pointHom
      (L.identityResidualMapToIdentity D m hm) (AffineEtaleReduction.affine (A := κ) E)) := by
  exact L.component_quotientfinite_extension_surjective_of_quotientIso D m hm E
    (L.quotientResidualIdentityFactor_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)


include Smoothness ReductiveGroups in
/-- The finite étale component group schemes
 satisfy (5b), and same restricted phi is surjective on every finite-extension
 field test as in (5c). The named component-sheaf formulation is separate. -/
theorem component_quotientof_smoothness_and_centre :
    (Mono (L.reducedKernelComponentsToAmbient D m hm) ∧
      IsIso (L.componentKernelComparison D m hm) ∧
      Flat (L.ambientComponentsToResidual D m hm).left ∧
      Surjective (L.ambientComponentsToResidual D m hm).left ∧
      LocallyOfFinitePresentation (L.ambientComponentsToResidual D m hm).left) ∧
    (∀ (E : Type u) [Field E] [Algebra κ E] [FiniteDimensional κ E],
      Function.Surjective (GroupSchemeKernel.pointHom
        (L.identityResidualMapToIdentity D m hm) (AffineEtaleReduction.affine (A := κ) E))) :=
  ⟨L.componentSequence_fppf_exact_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,
    fun E _ _ _ => L.component_quotientfinite_extension_surjective_of_smoothness_and_centre D m hm Smoothness ReductiveGroups E⟩

end LocalDensityMass.BasedLattice
