import LocalDensityMass.Foundations.HopfAlgebras.AffineFiniteCoordinateCoaction

/-! A same finite coordinate space represents every scalar-algebra point group.
The action and scalar-change squares retain the entire constructed coaction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction FiniteCoordinateSubcomodule
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
variable (T : Type u) [CommRing T] [Algebra k T]

/-- ALL coefficient evaluation, before extending the first scalar factor. -/
def evaluate (p : affine (A := k) T ⟶ affine (A := k) R) :
    carrier (k := k) R ⊗[k] R →ₗ[k] T ⊗[k] carrier (k := k) R :=
  (TensorProduct.comm k (carrier (k := k) R) T).toLinearMap.comp
    (TensorProduct.map LinearMap.id (coordinates R p).toLinearMap)

@[simp] theorem evaluate_tmul (p : affine (A := k) T ⟶ affine (A := k) R)
    (v : carrier (k := k) R) (r : R) :
    evaluate (k := k) R T p (v ⊗ₜ[k] r) = coordinates R p r ⊗ₜ[k] v := by simp [evaluate]

/-- The scalar extension of the same finite carrier, over every algebra T. -/
def action (p : affine (A := k) T ⟶ affine (A := k) R) :
    Module.End T (T ⊗[k] carrier (k := k) R) :=
  ((evaluate (k := k) R T p).comp (coaction (k := k) R)).liftBaseChange T

@[simp] theorem action_tmul (p : affine (A := k) T ⟶ affine (A := k) R)
    (c : T) (v : carrier (k := k) R) :
    action (k := k) R T p (c ⊗ₜ[k] v) = c • evaluate (k := k) R T p (coaction (k := k) R v) := by
  simp only [action,LinearMap.liftBaseChange_tmul,LinearMap.comp_apply]

/-- Evaluation at the unit is the counit contraction. -/
theorem evaluate_one (z : carrier (k := k) R ⊗[k] R) :
    evaluate (k := k) R T 1 z = (1 : T) ⊗ₜ[k] slice (epsilon (k := k) R) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,TensorProduct.tmul_add]
  | tmul v r =>
    rw [evaluate_tmul,slice_tmul,coordinates_one]
    change algebraMap k T (epsilon (k := k) R r) ⊗ₜ[k] v = 1 ⊗ₜ[k] (epsilon (k := k) R r • v)
    rw [TensorProduct.tmul_smul,Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul']

/-- The unit acts as the identity on the whole scalar extension. -/
theorem action_one : action (k := k) R T 1 = 1 := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add,Module.End.one_apply] using congrArg₂ (·+·) hx hy
  | tmul c v =>
    change action (k := k) R T 1 (c ⊗ₜ[k] v) = c ⊗ₜ[k] v
    rw [action_tmul,evaluate_one,coaction_counit,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

/-- Right scalar multiplication on the entire receiving tensor. -/
def rightScale : (T ⊗[k] carrier (k := k) R) ⊗[k] T →ₗ[k] T ⊗[k] carrier (k := k) R :=
  TensorProduct.lift (Algebra.lsmul k k (T ⊗[k] carrier (k := k) R) (A := T)).toLinearMap.flip

/-- Entire triple evaluation with the same two point coordinate maps. -/
def pairEvaluate (p q : affine (A := k) T ⟶ affine (A := k) R) :
    (carrier (k := k) R ⊗[k] R) ⊗[k] R →ₗ[k] T ⊗[k] carrier (k := k) R :=
  (rightScale (k := k) R T).comp (TensorProduct.map (evaluate (k := k) R T p) (coordinates R q).toLinearMap)

@[simp] theorem pairEvaluate_tmul (p q : affine (A := k) T ⟶ affine (A := k) R)
    (z : carrier (k := k) R ⊗[k] R) (r : R) :
    pairEvaluate (k := k) R T p q (z ⊗ₜ[k] r) = coordinates R q r • evaluate (k := k) R T p z := by
  simp [pairEvaluate,rightScale]

/-- Full left iteration of the finite coaction gives composed operators. -/
theorem action_evaluate (p q : affine (A := k) T ⟶ affine (A := k) R)
    (z : carrier (k := k) R ⊗[k] R) :
    action (k := k) R T p (evaluate (k := k) R T q z) =
      pairEvaluate (k := k) R T p q (TensorProduct.map (coaction (k := k) R) LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v r => simp

/-- The triple associator retains every coordinate product before quotienting. -/
theorem pairEvaluate_assoc (p q : affine (A := k) T ⟶ affine (A := k) R)
    (v : carrier (k := k) R) (w : R ⊗[k] R) :
    pairEvaluate (k := k) R T p q ((TensorProduct.assoc k (carrier (k := k) R) R R).symm (v ⊗ₜ[k] w)) =
      Algebra.TensorProduct.productMap (coordinates R p) (coordinates R q) w ⊗ₜ[k] v := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy,TensorProduct.add_tmul]
  | tmul x y =>
    simp only [TensorProduct.assoc_symm_tmul,pairEvaluate_tmul,evaluate_tmul,
      Algebra.TensorProduct.productMap_apply_tmul,TensorProduct.smul_tmul',smul_eq_mul,mul_comm]

/-- Whole point multiplication agrees with the right coaction iteration. -/
theorem evaluate_mul (p q : affine (A := k) T ⟶ affine (A := k) R)
    (z : carrier (k := k) R ⊗[k] R) :
    evaluate (k := k) R T (p*q) z =
      pairEvaluate (k := k) R T p q ((TensorProduct.assoc k (carrier (k := k) R) R R).symm
        (TensorProduct.map LinearMap.id (delta (k := k) R) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v r =>
    simp only [evaluate_tmul,TensorProduct.map_tmul,LinearMap.id_apply,pairEvaluate_assoc,
      coordinates_mul,AlgHom.comp_apply]
    rfl

/-- Categorical group law on every receiving algebra, with no reducedness premise. -/
theorem action_mul (p q : affine (A := k) T ⟶ affine (A := k) R) :
    action (k := k) R T (p*q) = action (k := k) R T p * action (k := k) R T q := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add,Module.End.mul_apply] using congrArg₂ (·+·) hx hy
  | tmul c v =>
    change action (k := k) R T (p*q) (c ⊗ₜ[k] v) =
      action (k := k) R T p (action (k := k) R T q (c ⊗ₜ[k] v))
    rw [action_tmul,action_tmul,map_smul,action_evaluate,evaluate_mul,← coaction_coassoc]

/-- Whole scalar-algebra point-group representation on same finite carrier. -/
def representation : (affine (A := k) T ⟶ affine (A := k) R) →*
    Module.End T (T ⊗[k] carrier (k := k) R) where
  toFun := action (k := k) R T
  map_one' := action_one (k := k) R T
  map_mul' := action_mul (k := k) R T

/-- Counit evaluation on the same scalar-extended finite carrier. -/
def counitEvaluate : T ⊗[k] carrier (k := k) R →ₗ[T] T :=
  ((Algebra.ofId k T).toLinearMap.comp ((epsilon (k := k) R).comp (carrier (k := k) R).subtype)).liftBaseChange T

/-- Entire point coefficients recovered from the evaluated finite coaction. -/
theorem counit_evaluate (p : affine (A := k) T ⟶ affine (A := k) R)
    (z : carrier (k := k) R ⊗[k] R) :
    counitEvaluate (k := k) R T (evaluate (k := k) R T p z) =
      coordinates R p (slice (epsilon (k := k) R)
        (TensorProduct.comm k R R (TensorProduct.map (carrier (k := k) R).subtype LinearMap.id z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v r =>
    simp [counitEvaluate,LinearMap.liftBaseChange_tmul,Algebra.smul_def,mul_comm]

/-- The same restricted action recovers every generator coefficient. -/
theorem action_counit (p : affine (A := k) T ⟶ affine (A := k) R) (v : carrier (k := k) R) :
    counitEvaluate (k := k) R T (action (k := k) R T p (1 ⊗ₜ[k] v)) = coordinates R p v.val := by
  rw [action_tmul,one_smul,counit_evaluate,coaction_spec,epsilon_left_delta]

/-- Faithfulness on every receiving algebra, including nonreduced and zero algebras. -/
theorem representation_injective : Function.Injective (representation (k := k) R T) := by
  intro p q hpq
  apply (coordinatesEquiv R).injective
  apply AlgHom.ext_of_adjoin_eq_top (AffineRegularPoints.generators_spec (k := k) R)
  intro r hr
  let v : carrier (k := k) R := ⟨r,generator_mem (k := k) R r hr⟩
  have he := LinearMap.congr_fun hpq (1 ⊗ₜ[k] v)
  have hc := congrArg (counitEvaluate (k := k) R T) he
  change counitEvaluate (k := k) R T (action (k := k) R T p (1 ⊗ₜ[k] v)) =
    counitEvaluate (k := k) R T (action (k := k) R T q (1 ⊗ₜ[k] v)) at hc
  rw [action_counit,action_counit] at hc
  change coordinates R p r = coordinates R q r
  exact hc

/-- Invertible operators, with point inverse giving the inverse endomorphism. -/
def representationUnits : (affine (A := k) T ⟶ affine (A := k) R) →*
    (Module.End T (T ⊗[k] carrier (k := k) R))ˣ where
  toFun p := ⟨representation (k := k) R T p,representation (k := k) R T p⁻¹,
    by rw [← map_mul,mul_inv_cancel,map_one],by rw [← map_mul,inv_mul_cancel,map_one]⟩
  map_one' := Units.ext (map_one (representation (k := k) R T))
  map_mul' p q := Units.ext (map_mul (representation (k := k) R T) p q)

theorem representationUnits_injective : Function.Injective (representationUnits (k := k) R T) := by
  intro p q hpq
  exact representation_injective (k := k) R T (congrArg Units.val hpq)

variable {U : Type u} [CommRing U] [Algebra k U]

/-- Entire scalar coefficient square for every tensor and arbitrary algebra map. -/
theorem evaluate_natural (f : T →ₐ[k] U)
    (p : affine (A := k) T ⟶ affine (A := k) R)
    (c : T) (z : carrier (k := k) R ⊗[k] R) :
    ScalarExtension.map f (c • evaluate (k := k) R T p z) =
      f c • evaluate (k := k) R U (pointsMap R f p) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | tmul v r =>
    rw [evaluate_tmul,evaluate_tmul]
    have hp : coordinates R (pointsMap R f p) = f.comp (coordinates R p) := coordinates_comp R f p
    rw [hp]
    simp [ScalarExtension.map,TensorProduct.smul_tmul']

/-- Every receiving-algebra action commutes with scalar extension. -/
theorem action_natural (f : T →ₐ[k] U)
    (p : affine (A := k) T ⟶ affine (A := k) R) (z : T ⊗[k] carrier (k := k) R) :
    ScalarExtension.map f (action (k := k) R T p z) =
      action (k := k) R U (pointsMap R f p) (ScalarExtension.map f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c v =>
    rw [action_tmul,evaluate_natural]
    simp only [ScalarExtension.map_tmul,action_tmul]
end LocalDensityMass.AffineFiniteCoordinate
