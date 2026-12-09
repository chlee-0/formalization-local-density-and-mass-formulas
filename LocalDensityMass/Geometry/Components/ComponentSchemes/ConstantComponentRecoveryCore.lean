import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosurePointLifts
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentFunctionReindex
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueTestCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisMorphismCore

/-! A constant cover splits the invariant component algebra.
All coefficients, Galois class fixedness and Hopf laws are constructed. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFunctionGroup
variable {k K C : Type u} [Field k] [Field K] [Algebra k K] [Fintype C] [DecidableEq C]

/-- Every field-valued function-algebra point has values in the base field, from complete characteristic idempotents. Empty indices are included. -/
theorem fieldPoint_scalar_range (φ : (C → k) →ₐ[k] K) (f : C → k) :
    ∃ a : k, algebraMap k K a = φ f := by
  let e := fun c : C => Pi.single (M := fun _ : C => k) c 1
  have he (c : C) : ∃ a : k, algebraMap k K a = φ (e c) := by
    have hi : IsIdempotentElem (e c) := by
      ext d
      simp only [e,Pi.mul_apply,Pi.single_apply]
      split_ifs <;> simp
    have hz : φ (e c) * (φ (e c)-1) = 0 := by rw [mul_sub,(hi.map φ).eq,mul_one,sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨0,(map_zero _).trans h.symm⟩
    · exact ⟨1,(map_one _).trans (sub_eq_zero.mp h).symm⟩
  choose a ha using he
  refine ⟨∑ c, f c * a c,?_⟩
  have hf : f = ∑ c, algebraMap k (C → k) (f c) * e c := by
    ext d
    simp [e,Pi.single_apply]
  conv_rhs => rw [hf,map_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_mul,map_mul,ha,φ.commutes]

/-- The existing same-field point-label theorem extends through whole
scalar descent, rather than a new receiving-field label certificate. -/
theorem fieldPoint_exists_unique (φ : (C → k) →ₐ[k] K) :
    ∃! c : C, ∀ f : C → k, φ f = algebraMap k K (f c) := by
  let ψ := scalarValuedDescent φ (fieldPoint_scalar_range φ)
  obtain ⟨c,hc,hu⟩ := algebraPoint_exists_unique ψ
  have hv (f : C → k) : algebraMap k K (ψ f) = φ f := scalarValuedDescent_apply φ (fieldPoint_scalar_range φ) f
  refine ⟨c,?_,?_⟩
  · intro f
    rw [← hv,hc]
    rfl
  · intro d hd
    apply hu
    apply AlgHom.ext
    intro f
    apply (algebraMap k K).injective
    exact (hv f).trans (hd f)
end LocalDensityMass.FiniteFunctionGroup

namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]
local instance constantRecoveryLabels : Group (Labels (K := K) E) := Con.group (ComponentPointGroup.congruence (fibre (K := K) E))
local instance constantRecoveryFinite : Finite (Labels (K := K) E) := GeometricComponentModel.labelsFinite _
local instance constantRecoveryFintype : Fintype (Labels (K := K) E) := Fintype.ofFinite _
local instance constantRecoveryDecidable : DecidableEq (Labels (K := K) E) := Classical.decEq _
local instance constantRecoveryGroup : GrpObj (invariantScheme (K := K) E) := targetGroup _
local instance constantRecoveryAffineGroup : GrpObj (AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)) := targetGroup _

/-- Invariant functions separate classes, by entire scalar
recovery, not by a point-only scheme detection assumption. -/
theorem evaluationHom_injective : Function.Injective (evaluationHom (K := K) E) := by
  intro c d h
  have he (w : K ⊗[k] invariantAlgebra (K := K) E) : scalarMap (K := K) E w c = scalarMap (K := K) E w d := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero,Pi.zero_apply]
    | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
    | tmul a f => exact congrArg (fun t : K => a*t) (AlgHom.congr_fun h f)
  by_contra hcd
  obtain ⟨w,hw⟩ := scalarMap_surjective (K := K) E (Pi.single (M := fun _ : Labels (K := K) E => K) c 1)
  have hv := he w
  rw [hw] at hv
  simp only [Pi.single_eq_same,Pi.single_apply,if_neg (Ne.symm hcd),one_ne_zero] at hv

/-- A scheme-surjective constant cover makes every invariant
coefficient scalar-valued at every class. -/
theorem coefficients_of_constant_cover {C : Type u} [Fintype C] [DecidableEq C]
    (φ : AffineEtaleReduction.affine (A := k) (C → k) ⟶ invariantScheme (K := AlgebraicClosure k) E)
    [Surjective φ.left] (f : invariantAlgebra (K := AlgebraicClosure k) E) (c : Labels (K := AlgebraicClosure k) E) :
    ∃ a : k, algebraMap k (AlgebraicClosure k) a = f.val c := by
  letI : IsAffine (AffineEtaleReduction.affine (A := k) (C → k)).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (C → k))))
  letI : IsAffine (invariantScheme (K := AlgebraicClosure k) E).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (invariantAlgebra (K := AlgebraicClosure k) E))))
  letI : Module.Finite k (invariantAlgebra (K := AlgebraicClosure k) E) := (invariantAlgebra_finiteEtale E).1
  letI : Module.Finite k (C → k) := (FiniteComponentIdempotents.split_finiteEtale (K := k) (C := C)).1
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) (C → k)).hom := by
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : LocallyOfFiniteType (invariantScheme (K := AlgebraicClosure k) E).hom := by
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let p := AffineEtaleReduction.affineMap (evaluationHom (K := AlgebraicClosure k) E c)
  obtain ⟨q,hq⟩ := AffineGeometricFinite.closure_points_surjective φ p
  let ψ := AffineEtaleReduction.coordinates (invariantAlgebra (K := AlgebraicClosure k) E) φ
  let τ := AffineEtaleReduction.coordinates (C → k) q
  obtain ⟨a,ha⟩ := FiniteFunctionGroup.fieldPoint_scalar_range τ (ψ f)
  refine ⟨a,ha.trans ?_⟩
  change q ≫ φ = p at hq
  have h := congrArg (AffineEtaleReduction.coordinates (invariantAlgebra (K := AlgebraicClosure k) E)) hq
  change AffineEtaleReduction.coordinates (invariantAlgebra (K := AlgebraicClosure k) E) (q ≫ φ) =
    AffineEtaleReduction.coordinates (invariantAlgebra (K := AlgebraicClosure k) E)
      (AffineEtaleReduction.affineMap (evaluationHom E c)) at h
  rw [← AffineEtaleReduction.affineMap_coordinates (invariantAlgebra (K := AlgebraicClosure k) E) φ,
    ComponentAffine.coordinates_postcompose,AffineEtaleReduction.coordinates_affineMap] at h
  exact AlgHom.congr_fun h f


variable (hr : ∀ (f : invariantAlgebra (K := K) E) (c : Labels (K := K) E), ∃ a : k, algebraMap k K a = f.val c)

include hr in
/-- Scalar values and invariant-function separation force the entire
old Galois class action to be trivial. -/
theorem constant_class_fixed (σ : K ≃ₐ[k] K) (c : Labels (K := K) E) : componentMulEquiv E σ c = c := by
  apply evaluationHom_injective E
  apply AlgHom.ext
  intro f
  obtain ⟨a,ha⟩ := hr f (componentMulEquiv E σ c)
  have h := congrFun (f.property σ) c
  change σ (f.val (componentMulEquiv E σ c)) = f.val c at h
  rw [← ha,σ.commutes] at h
  exact ha.symm.trans h

/-- Base-field evaluation, retaining every old coefficient. -/
def constantEvaluation (c : Labels (K := K) E) : invariantAlgebra (K := K) E →ₐ[k] k :=
  scalarValuedDescent (evaluationHom E c) (fun f => hr f c)

def constantCoordinates : invariantAlgebra (K := K) E →ₐ[k] (Labels (K := K) E → k) where
  toFun f c := constantEvaluation E hr c f
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' f g := funext fun _ => map_add _ f g
  map_mul' f g := funext fun _ => map_mul _ f g
  commutes' a := funext fun c => (constantEvaluation E hr c).commutes a

theorem constantCoordinates_value (f : invariantAlgebra (K := K) E) (c : Labels (K := K) E) :
    algebraMap k K (constantCoordinates E hr f c) = f.val c := scalarValuedDescent_apply (evaluationHom E c) (fun b => hr b c) f

def constantLift : (Labels (K := K) E → k) →ₐ[k] invariantAlgebra (K := K) E where
  toFun f := ⟨fun c => algebraMap k K (f c),by
    intro σ
    funext c
    change σ (algebraMap k K (f (componentMulEquiv E σ c))) = algebraMap k K (f c)
    rw [constant_class_fixed E hr σ c,σ.commutes]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' f g := Subtype.ext (funext fun c => map_add _ _ _)
  map_mul' f g := Subtype.ext (funext fun c => map_mul _ _ _)
  commutes' _ := Subtype.ext rfl

/-- Whole algebra iso, with both inverse maps. -/
def constantAlgEquiv : invariantAlgebra (K := K) E ≃ₐ[k] (Labels (K := K) E → k) :=
  AlgEquiv.ofAlgHom (constantCoordinates E hr) (constantLift E hr)
    (by
      apply AlgHom.ext
      intro f
      funext c
      apply (algebraMap k K).injective
      exact constantCoordinates_value E hr (constantLift E hr f) c)
    (by
      apply AlgHom.ext
      intro f
      apply Subtype.ext
      funext c
      exact constantCoordinates_value E hr f c)

theorem constantCoordinates_counit : (FiniteFunctionGroup.counit (k := k) (C := Labels (K := K) E)).comp
    (constantCoordinates E hr) = AffineEtaleReduction.counit (A := k) (invariantAlgebra (K := K) E) := by
  rw [target_counit]
  apply AlgHom.ext
  intro f
  apply (algebraMap k K).injective
  exact (constantCoordinates_value E hr f 1).trans (counit_coefficient E f).symm

theorem constantCoordinates_pair (w : invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E)
    (c d : Labels (K := K) E) :
    algebraMap k K (Algebra.TensorProduct.productMap
      ((Pi.evalAlgHom k (fun _ : Labels (K := K) E => k) c).comp (constantCoordinates E hr))
      ((Pi.evalAlgHom k (fun _ : Labels (K := K) E => k) d).comp (constantCoordinates E hr)) w) =
        pairCoordinates (K := K) E w (c,d) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul f g =>
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_mul,pairCoordinates_tmul]
    exact congrArg₂ (·*·) (constantCoordinates_value E hr f c) (constantCoordinates_value E hr g d)

theorem constantCoordinates_product (c d : Labels (K := K) E) :
    (Algebra.TensorProduct.productMap
      ((Pi.evalAlgHom k (fun _ : Labels (K := K) E => k) c).comp (constantCoordinates E hr))
      ((Pi.evalAlgHom k (fun _ : Labels (K := K) E => k) d).comp (constantCoordinates E hr))).comp
        (AffineEtaleReduction.comultiplication (A := k) (invariantAlgebra (K := K) E)) =
      (Pi.evalAlgHom k (fun _ : Labels (K := K) E => k) (c*d)).comp (constantCoordinates E hr) := by
  rw [target_comultiplication]
  apply AlgHom.ext
  intro f
  apply (algebraMap k K).injective
  exact (constantCoordinates_pair E hr _ c d).trans
    ((delta_coefficient E f c d).trans (constantCoordinates_value E hr f (c*d)).symm)

local instance constantRecoveryFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := k) (Labels (K := K) E → k)) := FiniteFunctionGroup.schemeGroup

def constantSchemeIso : AffineEtaleReduction.affine (A := k) (Labels (K := K) E → k) ≅ invariantScheme (K := K) E :=
  ComponentAffine.algebraIso (constantAlgEquiv E hr)

theorem constantSchemeIso_isMonHom : IsMonHom (constantSchemeIso E hr).hom :=
  FiniteFunctionGroup.isMonHom_of_evaluations (constantCoordinates E hr)
    (constantCoordinates_counit E hr) (constantCoordinates_product E hr)

theorem constantSchemeIso_inv_isMonHom : IsMonHom (constantSchemeIso E hr).inv := by
  letI := constantSchemeIso_isMonHom E hr
  infer_instance

/-- Label point on the same invariant component scheme. -/
def constantLabelPoint (c : Labels (K := K) E) :
    AffineEtaleReduction.affine (A := k) K ⟶ invariantScheme (K := K) E :=
  AffineEtaleReduction.affineMap (evaluationHom E c)

include hr in
/-- Labels and all K-test component points agree,
with no point-label model premise. -/
theorem constantLabelPoint_bijective : Function.Bijective (constantLabelPoint (K := K) E) := by
  refine ⟨?_,?_⟩
  · intro c d h
    apply evaluationHom_injective E
    simpa only [constantLabelPoint,AffineEtaleReduction.coordinates_affineMap] using
      (congrArg (AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E)) h)
  · intro p
    let θ := constantAlgEquiv E hr
    let ψ := AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) p
    obtain ⟨c,hc,_⟩ := FiniteFunctionGroup.fieldPoint_exists_unique (ψ.comp θ.symm.toAlgHom)
    refine ⟨c,?_⟩
    apply (AffineEtaleReduction.coordinatesEquiv (invariantAlgebra (K := K) E)).injective
    change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (constantLabelPoint E c) =
      AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) p
    rw [constantLabelPoint,AffineEtaleReduction.coordinates_affineMap]
    apply AlgHom.ext
    intro f
    have h := hc (θ f)
    change ψ (θ.symm (θ f)) = algebraMap k K (θ f c) at h
    rw [θ.symm_apply_apply] at h
    exact (constantCoordinates_value E hr f c).symm.trans h.symm

include hr in
/-- Test label group equivalence with values. -/
def constantLabelPointsMulEquiv : Labels (K := K) E ≃*
    (AffineEtaleReduction.affine (A := k) K ⟶ invariantScheme (K := K) E) := by
  letI := algebraPointGroup (K := K) E K
  let φ : Labels (K := K) E →* (AffineEtaleReduction.affine (A := k) K ⟶ invariantScheme (K := K) E) := {
    toFun := constantLabelPoint E
    map_one' := by
      apply (AffineEtaleReduction.coordinatesEquiv (invariantAlgebra (K := K) E)).injective
      change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (constantLabelPoint E 1) =
        AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) 1
      rw [constantLabelPoint,AffineEtaleReduction.coordinates_affineMap,AffineEtaleReduction.coordinates_one]
      rw [target_counit]
      exact (evaluationHom E).map_one
    map_mul' c d := by
      apply (AffineEtaleReduction.coordinatesEquiv (invariantAlgebra (K := K) E)).injective
      change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E)
          (AffineEtaleReduction.affineMap (evaluationHom (K := K) E (c*d))) =
        AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E)
          (AffineEtaleReduction.affineMap (evaluationHom (K := K) E c) *
            AffineEtaleReduction.affineMap (evaluationHom (K := K) E d))
      rw [AffineEtaleReduction.coordinates_mul,
        AffineEtaleReduction.coordinates_affineMap,
        AffineEtaleReduction.coordinates_affineMap,
        AffineEtaleReduction.coordinates_affineMap,target_comultiplication]
      exact (evaluationHom E).map_mul c d }
  exact MulEquiv.ofBijective φ (constantLabelPoint_bijective E hr)

/-- Reindex the whole recovered algebra by a finite group equivalence. -/
def reindexedAlgEquiv {C : Type u} [Group C] [Fintype C] [DecidableEq C]
    (e : Labels (K := K) E ≃* C) : invariantAlgebra (K := K) E ≃ₐ[k] (C → k) :=
  (constantAlgEquiv E hr).trans (ComponentSplitField.reindex (K := k) e.symm.toEquiv)

theorem reindexedAlgEquiv_value {C : Type u} [Group C] [Fintype C] [DecidableEq C]
    (e : Labels (K := K) E ≃* C) (f : invariantAlgebra (K := K) E) (c : C) :
    algebraMap k K (reindexedAlgEquiv E hr e f c) = f.val (e.symm c) :=
  constantCoordinates_value E hr f (e.symm c)

def reindexedSchemeIso {C : Type u} [Group C] [Fintype C] [DecidableEq C]
    (e : Labels (K := K) E ≃* C) :
    AffineEtaleReduction.affine (A := k) (C → k) ≅ invariantScheme (K := K) E :=
  ComponentAffine.algebraIso (reindexedAlgEquiv E hr e)

local instance constantRecoveryReindexedGroup {C : Type u} [Group C] [Fintype C] [DecidableEq C] :
    GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) := FiniteFunctionGroup.schemeGroup

theorem reindexedSchemeIso_isMonHom {C : Type u} [Group C] [Fintype C] [DecidableEq C]
    (e : Labels (K := K) E ≃* C) : IsMonHom (reindexedSchemeIso E hr e).hom := by
  apply FiniteFunctionGroup.isMonHom_of_evaluations (reindexedAlgEquiv E hr e).toAlgHom
  · rw [target_counit]
    apply AlgHom.ext
    intro f
    apply (algebraMap k K).injective
    change algebraMap k K (reindexedAlgEquiv E hr e f 1) = _
    rw [reindexedAlgEquiv_value,e.symm.map_one]
    exact (counit_coefficient E f).symm
  · intro c d
    change (Algebra.TensorProduct.productMap
      ((Pi.evalAlgHom k (fun _ => k) (e.symm c)).comp (constantCoordinates E hr))
      ((Pi.evalAlgHom k (fun _ => k) (e.symm d)).comp (constantCoordinates E hr))).comp
      (AffineEtaleReduction.comultiplication (A := k) (invariantAlgebra (K := K) E)) =
      (Pi.evalAlgHom k (fun _ => k) (e.symm (c*d))).comp (constantCoordinates E hr)
    rw [e.symm.map_mul]
    exact constantCoordinates_product E hr _ _

/-- Entire coefficient square for inverse scheme maps on points. -/
theorem reindexedSchemeIso_inverse_label {C : Type u} [Group C] [Fintype C] [DecidableEq C]
    (e : Labels (K := K) E ≃* C) (c : Labels (K := K) E) :
    constantLabelPoint E c ≫ (reindexedSchemeIso E hr e).inv =
      AffineEtaleReduction.affineMap ((Algebra.ofId k K).comp (Pi.evalAlgHom k (fun _ : C => k) (e c))) := by
  let θ := reindexedAlgEquiv E hr e
  apply (AffineEtaleReduction.coordinatesEquiv (C → k)).injective
  change AffineEtaleReduction.coordinates (C → k)
    (AffineEtaleReduction.affineMap (evaluationHom (K := K) E c) ≫
      AffineEtaleReduction.affineMap θ.symm.toAlgHom) =
    AffineEtaleReduction.coordinates (C → k) (AffineEtaleReduction.affineMap
      ((Algebra.ofId k K).comp (Pi.evalAlgHom k (fun _ : C => k) (e c))))
  rw [ComponentAffine.coordinates_postcompose,
    AffineEtaleReduction.coordinates_affineMap,AffineEtaleReduction.coordinates_affineMap]
  apply AlgHom.ext
  intro f
  have h := reindexedAlgEquiv_value E hr e (θ.symm f) (e c)
  change algebraMap k K (θ (θ.symm f) (e c)) = _ at h
  rw [θ.apply_symm_apply,e.symm_apply_apply] at h
  exact h.symm

end LocalDensityMass.ComponentGalois
