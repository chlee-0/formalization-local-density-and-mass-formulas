import LocalDensityMass.Geometry.Kernel.IdentityComponent.GeometricLangBaseChangeCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentModelCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityOrbitKernel
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentitySmooth

/-! U0 Lang correction and restricted phi rational surjectivity
 over every finite receiving field, with scalar-fibre/group triangles. -/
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
local instance finiteLangGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance finiteLangQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance finiteLangNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance finiteLangNAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.reducedKernelIdentityRing D m hm)) := L.reducedKernelIdentityGroup D m hm
local instance finiteLangGAffine : IsAffine (L.identityKernelObject D m).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.identityKernelRing D m))))
local instance finiteLangQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance finiteLangQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance finiteLangPiHom : IsMonHom (L.identityRightInvariantProjection D m hm) := L.identityRightInvariantProjection_isMonHom D m hm
local instance finiteLangNHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) := L.reducedKernelIdentityToIdentity_isMonHom D m hm


variable (E : Type u) [Field E] [Fintype E] [Algebra κ E]
local instance finiteLangRightN : Algebra E (L.reducedKernelIdentityRing D m hm ⊗[κ] E) := Algebra.TensorProduct.rightAlgebra
local instance finiteLangTensorNGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.reducedKernelIdentityRing D m hm ⊗[κ] E)) := GroupFiberNeighborhood.tensorGroup (A := κ) (L.reducedKernelIdentityRing D m hm) E
local instance finiteLangFieldGGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).obj (L.identityKernelObject D m)) := Functor.grpObjObj
local instance finiteLangFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance finiteLangFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).obj (L.reducedKernelIdentityObject D m hm)) := Functor.grpObjObj

/-- U0 has connected geometric fibre over every finite receiving
 field. The whole tensor-tower and algebraic-closure comparisons are constructed. -/
theorem u0FiniteField_geometricallyConnected :
    ConnectedSpace (PrimeSpectrum ((L.reducedKernelIdentityRing D m hm ⊗[κ] E) ⊗[E] AlgebraicClosure E)) := by
  letI : Algebra.IsAlgebraic κ E := Algebra.IsAlgebraic.of_finite κ E
  letI : Algebra.IsAlgebraic κ (AlgebraicClosure E) := Algebra.IsAlgebraic.trans κ E _
  letI := L.reducedKernelIdentity_geometricallyConnected D m hm
  exact GeometricLangBaseChange.finite_base_connected (k := κ) (L.reducedKernelIdentityRing D m hm) E (AlgebraicClosure E)

/-- Lang surjectivity for same U0 scalar group over every
 finite receiving field, with the cardinal Frobenius and all coefficients. -/
theorem u0FiniteField_lang_surjective :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := E) (AlgebraicClosure E) ⟶
      AffineEtaleReduction.affine (A := E) (L.reducedKernelIdentityRing D m hm ⊗[κ] E) =>
        p ≫ FiniteFieldScheme.lang E (L.reducedKernelIdentityRing D m hm ⊗[κ] E)) := by
  letI : Algebra.Smooth κ (L.reducedKernelIdentityRing D m hm) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (L.reducedKernelIdentity_smooth D m hm))
  letI := ScalarLang.scalarSmooth κ (L.reducedKernelIdentityRing D m hm) E
  letI := L.u0FiniteField_geometricallyConnected D m hm E
  exact FiniteFieldLangLift.lang_field_surjective (k := E) _

omit [Fintype E] in
/-- Whole pi-kernel lifts commute with the scalar-fibre test
 equivalence. No receiving-field kernel model or lift certificate is supplied. -/
theorem identityProjectionField_kernel_lift
    (X : Over (NaiveOrthogonal.Base (A := E)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).obj (L.identityKernelObject D m))
    (hp : p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).map
      (L.identityRightInvariantProjection D m hm) = 1) :
    ∃ a : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).obj (L.reducedKernelIdentityObject D m hm),
      a ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).map
        (L.reducedKernelIdentityToIdentity D m hm) = p := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) E
  let α := ScalarFiber.testPointsMulEquiv b (L.identityKernelObject D m) X
  let β := ScalarFiber.testPointsMulEquiv b (L.identityRightInvariantObject D m hm) X
  let γ := ScalarFiber.testPointsMulEquiv b (L.reducedKernelIdentityObject D m hm) X
  have h : α p ≫ L.identityRightInvariantProjection D m hm = 1 := by
    change ScalarFiber.testPointToBase b (L.identityKernelObject D m) X p ≫ _ = 1
    rw [← ScalarFiber.testPointToBase_postcomp, hp]
    exact β.map_one
  obtain ⟨a,ha,_⟩ := L.identityRightInvariantKernel_unique_u0_lift D m hm _ (α p) h
  refine ⟨γ.symm a,α.injective ?_⟩
  change ScalarFiber.testPointToBase b (L.identityKernelObject D m) X (_ ≫ _) = α p
  rw [ScalarFiber.testPointToBase_postcomp]
  change γ (γ.symm a) ≫ _ = α p
  rw [γ.apply_symm_apply,ha]

/-- Every rational point of same Q over every finite receiving field has an
 Gtilde0 lift, constructed by U0 Lang correction. -/
theorem identityProjection_finiteField_points_surjective :
    Function.Surjective (GroupSchemeKernel.pointHom
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)).map
        (L.identityRightInvariantProjection D m hm)) (AffineEtaleReduction.affine (A := E) E)) := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) E
  let T := Over.pullback b
  let e : T.obj (L.reducedKernelIdentityObject D m hm) ≅
      AffineEtaleReduction.affine (A := E) (L.reducedKernelIdentityRing D m hm ⊗[κ] E) :=
    GroupFiberNeighborhood.tensorOverIso (A := κ) (L.reducedKernelIdentityRing D m hm) E
  let i := e.inv ≫ T.map (L.reducedKernelIdentityToIdentity D m hm)
  let f := T.map (L.identityRightInvariantProjection D m hm)
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom i := CategoryTheory.instIsMonHomComp _ _
  letI : LocallyOfFiniteType (L.identityKernelObject D m).hom := by
    letI := L.identityKernelProjection_smooth D m hm
    infer_instance
  letI := (GeometricComponentModel.field_geometry (K := E) (L.identityKernelObject D m)).1
  letI := (GeometricComponentModel.field_geometry (K := E) (L.identityKernelObject D m)).2
  letI := (GeometricComponentModel.field_geometry (K := E) (L.identityRightInvariantObject D m hm)).1
  letI := (GeometricComponentModel.field_geometry (K := E) (L.identityRightInvariantObject D m hm)).2
  letI : Surjective f.left := MorphismProperty.overPullbackMap (P := @Surjective) b _
    (L.identityRightInvariantProjection_flat_surjective D m hm).2
  have hi : i ≫ f = 1 := by
    dsimp only [i,f]
    rw [Category.assoc,← T.map_comp,L.identityRightInvariantProjection_subgroup_unit,MonObj.one_comp,T.map_one,MonObj.comp_one]
  apply FiniteFieldLangLift.rational_surjective_over f i hi
  · intro p hp
    obtain ⟨a,ha⟩ := L.identityProjectionField_kernel_lift D m hm E _ p hp
    refine ⟨a ≫ e.hom,?_⟩
    dsimp only [i]
    rw [Category.assoc,← Category.assoc e.hom e.inv,Iso.hom_inv_id,Category.id_comp,ha]
  · exact L.u0FiniteField_lang_surjective D m hm E


end LocalDensityMass.BasedLattice
