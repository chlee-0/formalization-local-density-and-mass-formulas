import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore
import LocalDensityMass.Foundations.FiniteGroups.SemilinearPointFamiliesCore

/-! Every field-valued point of the retained finite-function group is evaluation
at one unique group label. No algebraic closedness or point certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFunctionGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {E C : Type u} [Field E] [Fintype C] [DecidableEq C]

/-- Complete characteristic idempotents give the unique evaluation of every algebra point. -/
theorem algebraPoint_exists_unique (φ : (C → E) →ₐ[E] E) :
    ∃! c : C, φ = Pi.evalAlgHom E (fun _ : C => E) c := by
  let e : C → (C → E) := fun c => Pi.single c 1
  have he : CompleteOrthogonalIdempotents e := CompleteOrthogonalIdempotents.single (fun _ : C => E)
  have hex : ∃ c, φ (e c) ≠ 0 := by
    by_contra! hn
    have hs : ∑ c, φ (e c) = 1 := by rw [← map_sum, he.complete, map_one]
    simp only [hn, Finset.sum_const_zero] at hs
    exact zero_ne_one hs
  obtain ⟨c, hc⟩ := hex
  have hi : φ (e c) = 1 := by
    have h := (he.idem c).map φ
    have hz : φ (e c) * (φ (e c) - 1) = 0 := by rw [mul_sub, h.eq, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)
  have hv (f : C → E) : φ f = f c := by
    have hm : e c * f = algebraMap E (C → E) (f c) * e c := by
      ext d
      simp only [e, Pi.mul_apply, Pi.algebraMap_apply, Pi.single_apply]
      split_ifs with h
      · subst d; simp
      · simp
    have h := congrArg φ hm
    simpa only [map_mul, hi, one_mul, mul_one, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h
  refine ⟨c, AlgHom.ext hv, ?_⟩
  intro d hd
  have h := AlgHom.congr_fun hd (e c)
  rw [hi] at h
  change 1 = Pi.single (M := fun _ : C => E) c (1 : E) d at h
  by_contra hdc
  simp only [Pi.single_apply, if_neg hdc, one_ne_zero] at h

/-- Terminal field-test point, from the evaluation algebra map. -/
def evaluationPoint (c : C) : ComponentPointGroup.Points
    (AffineEtaleReduction.affine (A := E) (C → E)) :=
  (ComponentAffine.sameFieldTestIso (k := E)).inv ≫
    AffineEtaleReduction.affineMap (Pi.evalAlgHom E (fun _ : C => E) c)

omit [Fintype C] [DecidableEq C] in
/-- Entire function coordinates of the evaluation point. -/
theorem evaluationPoint_coordinates (c : C) :
    ComponentAffine.fieldPointCoordinates (evaluationPoint (E := E) c) =
      Pi.evalAlgHom E (fun _ : C => E) c := by
  rw [← ComponentAffine.sameFieldTest_coordinates]
  change AffineEtaleReduction.coordinates (C → E)
    ((ComponentAffine.sameFieldTestIso (k := E)).hom ≫
      ((ComponentAffine.sameFieldTestIso (k := E)).inv ≫ _)) = _
  rw [Iso.hom_inv_id_assoc, AffineEtaleReduction.coordinates_affineMap]

omit [Fintype C] in
/-- Distinct labels are detected by the characteristic function. -/
theorem evaluationPoint_injective : Function.Injective (evaluationPoint (E := E) (C := C)) := by
  intro c d h
  have he := congrArg ComponentAffine.fieldPointCoordinates h
  rw [evaluationPoint_coordinates, evaluationPoint_coordinates] at he
  have hv := AlgHom.congr_fun he (Pi.single (M := fun _ : C => E) c 1)
  change Pi.single (M := fun _ : C => E) c (1 : E) c = Pi.single (M := fun _ : C => E) c (1 : E) d at hv
  by_contra hcd
  simp only [Pi.single_eq_same, Pi.single_apply, if_neg (Ne.symm hcd), one_ne_zero] at hv

/-- Every terminal point is evaluation, without a geometric point-label assumption. -/
theorem evaluationPoint_surjective : Function.Surjective (evaluationPoint (E := E) (C := C)) := by
  intro p
  obtain ⟨c,hc,_⟩ := algebraPoint_exists_unique (ComponentAffine.fieldPointCoordinates p)
  refine ⟨c, ?_⟩
  apply SemilinearPointFamily.points_ext
  intro f
  rw [evaluationPoint_coordinates, hc]

variable [Group C]
local instance labelledFunctionGroupCore : GrpObj (AffineEtaleReduction.affine (A := E) (C → E)) :=
  schemeGroup

omit [Group C] in
/-- Whole tensor evaluation of the pair of field points. -/
theorem point_pair_evaluation (w : (C → E) ⊗[E] (C → E)) (c d : C) :
    Algebra.TensorProduct.productMap (Pi.evalAlgHom E (fun _ : C => E) c)
      (Pi.evalAlgHom E (fun _ : C => E) d) w = (pairEquiv (k := E) (C := C)) w (c,d) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul f g => rw [mixedEquiv_tmul]; rfl

/-- The true categorical point product is the group product. -/
theorem evaluationPoint_mul (c d : C) :
    evaluationPoint (E := E) (c*d) = evaluationPoint c * evaluationPoint d := by
  apply SemilinearPointFamily.points_ext
  intro f
  rw [evaluationPoint_coordinates, ComponentAffine.fieldPointCoordinates_mul,
    evaluationPoint_coordinates, evaluationPoint_coordinates]
  change f (c*d) = Algebra.TensorProduct.productMap (Pi.evalAlgHom E (fun _ : C => E) c)
    (Pi.evalAlgHom E (fun _ : C => E) d) (AffineEtaleReduction.comultiplication (A := E) (C → E) f)
  rw [extracted_comultiplication_eq, point_pair_evaluation, comultiplication_coefficient]

/-- Group equivalence from labels to all terminal points. -/
def evaluationPointEquiv : C ≃* ComponentPointGroup.Points
    (AffineEtaleReduction.affine (A := E) (C → E)) :=
  MulEquiv.ofBijective (⟨evaluationPoint, evaluationPoint_mul⟩ : MulHom C
    (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (C → E))))
    ⟨evaluationPoint_injective, evaluationPoint_surjective⟩

/-- Every point retains all coefficients at its recovered label. -/
theorem evaluationPointEquiv_symm_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (C → E))) (f : C → E) :
    ComponentAffine.fieldPointCoordinates p f = f ((evaluationPointEquiv (E := E)).symm p) := by
  have h := congrArg (fun q => ComponentAffine.fieldPointCoordinates q f)
    ((evaluationPointEquiv (E := E) (C := C)).apply_symm_apply p)
  change ComponentAffine.fieldPointCoordinates (evaluationPoint (E := E) ((evaluationPointEquiv (E := E)).symm p)) f =
    ComponentAffine.fieldPointCoordinates p f at h
  rw [evaluationPoint_coordinates] at h
  exact h.symm

end LocalDensityMass.FiniteFunctionGroup
