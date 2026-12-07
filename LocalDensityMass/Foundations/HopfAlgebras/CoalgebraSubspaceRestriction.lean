import LocalDensityMass.Foundations.FlatDescent.TensorSubalgebraIntersection
import Mathlib.RingTheory.Coalgebra.Hom

/-! Restrict the same coalgebra to a tensor-stable linear subspace.
The splitting is linear only. No algebra or coalgebra retraction is assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.CoalgebraSubspaceRestriction
universe u
variable {k R : Type u} [Field k] [AddCommGroup R] [Module k R] [Coalgebra k R]
  (V : Submodule k R)

def retraction : R →ₗ[k] V := V.subtype.leftInverse
theorem retraction_apply (x : V) : retraction V x.val = x :=
  LinearMap.leftInverse_apply_of_inj V.ker_subtype x
def square : V ⊗[k] V →ₗ[k] R ⊗[k] R := TensorProduct.map V.subtype V.subtype
def cube : V ⊗[k] (V ⊗[k] V) →ₗ[k] R ⊗[k] (R ⊗[k] R) :=
  TensorProduct.map V.subtype (square V)

theorem square_injective : Function.Injective (square V) := by
  have h : Function.LeftInverse (TensorProduct.map (retraction V) (retraction V)) (square V) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp [square,retraction_apply]
  exact h.injective

theorem cube_injective : Function.Injective (cube V) := by
  have h : Function.LeftInverse
      (TensorProduct.map (retraction V) (TensorProduct.map (retraction V) (retraction V))) (cube V) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
      | tmul y z => simp [cube,square,retraction_apply]
  exact h.injective

def comul : V →ₗ[k] V ⊗[k] V :=
  (TensorProduct.map (retraction V) (retraction V)).comp
    ((Coalgebra.comul (R := k)).comp V.subtype)
def counit : V →ₗ[k] k := (Coalgebra.counit (R := k)).comp V.subtype

variable (hV : ∀ x : V, Coalgebra.comul (R := k) x.val ∈ LinearMap.range (square V))

include hV in
/-- The whole coproduct is retained by the both-factor inclusion. -/
theorem comul_spec (x : V) : square V (comul V x) = Coalgebra.comul (R := k) x.val := by
  obtain ⟨z,hz⟩ := hV x
  change square V (TensorProduct.map (retraction V) (retraction V)
    (Coalgebra.comul (R := k) x.val)) = _
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [square,retraction_apply]

include hV in
theorem left_counit (x : V) : TensorProduct.map (counit V) LinearMap.id (comul V x) = 1 ⊗ₜ[k] x := by
  apply (TensorProduct.lid k V).injective
  apply V.injective_subtype
  have he (z : V ⊗[k] V) :
      V.subtype ((TensorProduct.lid k V) (TensorProduct.map (counit V) LinearMap.id z)) =
      (TensorProduct.lid k R) (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id (square V z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp [counit,square]
  rw [he,comul_spec V hV,TensorProduct.lid_tmul,one_smul]
  change (TensorProduct.lid k R) (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id
    (Coalgebra.comul (R := k) x.val)) = x.val
  simpa only [LinearMap.rTensor,TensorProduct.lid_tmul,one_smul] using
    congrArg (TensorProduct.lid k R) (Coalgebra.rTensor_counit_comul x.val)

include hV in
theorem right_counit (x : V) : TensorProduct.map LinearMap.id (counit V) (comul V x) = x ⊗ₜ[k] 1 := by
  apply (TensorProduct.rid k V).injective
  apply V.injective_subtype
  have he (z : V ⊗[k] V) :
      V.subtype ((TensorProduct.rid k V) (TensorProduct.map LinearMap.id (counit V) z)) =
      (TensorProduct.rid k R) (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) (square V z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp [counit,square]
  rw [he,comul_spec V hV,TensorProduct.rid_tmul,one_smul]
  change (TensorProduct.rid k R) (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k))
    (Coalgebra.comul (R := k) x.val)) = x.val
  simpa only [LinearMap.lTensor,TensorProduct.rid_tmul,one_smul] using
    congrArg (TensorProduct.rid k R) (Coalgebra.lTensor_counit_comul x.val)

/-- Tensor associators commute with the same whole inclusion. -/
theorem cube_assoc (z : (V ⊗[k] V) ⊗[k] V) :
    cube V ((TensorProduct.assoc k V V V) z) =
      (TensorProduct.assoc k R R R) (TensorProduct.map (square V) V.subtype z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
    | tmul a b => rfl

include hV in
theorem map_left (z : V ⊗[k] V) :
    TensorProduct.map (square V) V.subtype (TensorProduct.map (comul V) LinearMap.id z) =
      TensorProduct.map (Coalgebra.comul (R := k)) LinearMap.id (square V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change square V (comul V x) ⊗ₜ[k] y.val = Coalgebra.comul (R := k) x.val ⊗ₜ[k] y.val
    rw [comul_spec V hV]

include hV in
theorem map_right (z : V ⊗[k] V) :
    cube V (TensorProduct.map LinearMap.id (comul V) z) =
      TensorProduct.map LinearMap.id (Coalgebra.comul (R := k)) (square V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change x.val ⊗ₜ[k] square V (comul V y) = x.val ⊗ₜ[k] Coalgebra.comul (R := k) y.val
    rw [comul_spec V hV]

include hV in
theorem coassoc (x : V) :
    (TensorProduct.assoc k V V V) (TensorProduct.map (comul V) LinearMap.id (comul V x)) =
      TensorProduct.map LinearMap.id (comul V) (comul V x) := by
  apply cube_injective V
  rw [cube_assoc,map_left V hV,map_right V hV,comul_spec V hV]
  exact Coalgebra.coassoc_apply x.val

/-- Coalgebra laws, not an assumed restricted-coalgebra certificate. -/
def coalgebra : Coalgebra k V where
  comul := comul V
  counit := counit V
  coassoc := by ext x; exact coassoc V hV x
  rTensor_counit_comp_comul := by ext x; exact left_counit V hV x
  lTensor_counit_comp_comul := by ext x; exact right_counit V hV x

/-- Inclusion with both whole coalgebra diagrams. -/
def inclusion : letI := coalgebra V hV; V →ₗc[k] R := by
  letI := coalgebra V hV
  exact { V.subtype with
    counit_comp := rfl
    map_comp_comul := by ext x; exact comul_spec V hV x }

end LocalDensityMass.CoalgebraSubspaceRestriction
