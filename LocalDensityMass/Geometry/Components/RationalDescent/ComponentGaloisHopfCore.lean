import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentUnitInverse
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisRecoveryCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentProductScalarRecovery

/-! Base-field Hopf operations on same component invariants.
All preimages and entire algebra equations are constructed, not supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

local instance hopfLabelGroup : Group (Labels (K := K) E) :=
  Con.group (ComponentPointGroup.congruence (fibre (K := K) E))
local instance hopfLabelDivisionMonoid : DivisionMonoid (Labels (K := K) E) :=
  @Group.toDivisionMonoid _ (hopfLabelGroup (K := K) E)
local instance hopfLabelInvolutiveInv : InvolutiveInv (Labels (K := K) E) :=
  @DivisionMonoid.toInvolutiveInv _ (hopfLabelDivisionMonoid (K := K) E)
local instance hopfPairRing : CommRing (invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) :=
  Algebra.TensorProduct.instCommRing
local instance hopfPairAlgebra : Algebra k (invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) :=
  Algebra.TensorProduct.instAlgebra
local instance hopfTripleRing : CommRing ((invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) ⊗[k]
    invariantAlgebra (K := K) E) := Algebra.TensorProduct.instCommRing
local instance hopfTripleAlgebra : Algebra k ((invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) ⊗[k]
    invariantAlgebra (K := K) E) := Algebra.TensorProduct.instAlgebra

/-- Identity coefficient belongs to the base field. -/
theorem counitPreimage (f : invariantAlgebra (K := K) E) :
    ∃ a : k, algebraMap k K a = f.val 1 := by
  apply SemilinearFunctions.fixed_scalar_range
  intro σ
  have h := congrFun (f.property σ) 1
  change σ (f.val (componentMulEquiv E σ 1)) = f.val 1 at h
  rw [map_one] at h
  exact h

/-- Counit over k. No scalar-value or descent certificate. -/
def counit : invariantAlgebra (K := K) E →ₐ[k] k :=
  scalarValuedDescent ((Pi.evalAlgHom k (fun _ : Labels (K := K) E => K) 1).comp
    (invariantAlgebra (K := K) E).val) (counitPreimage (K := K) E)

theorem counit_coefficient (f : invariantAlgebra (K := K) E) :
    algebraMap k K (counit (K := K) E f) = f.val 1 := scalarValuedDescent_apply _ _ f

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- Group inversion preserves every invariant function. -/
theorem antipode_mem (f : invariantAlgebra (K := K) E) :
    (fun c : Labels (K := K) E => f.val c⁻¹) ∈ invariantAlgebra (K := K) E := by
  intro σ
  funext c
  change σ (f.val (componentMulEquiv E σ c)⁻¹) = f.val c⁻¹
  rw [← map_inv]
  exact congrFun (f.property σ) c⁻¹

/-- Involutive base-field algebra automorphism. -/
def antipode : invariantAlgebra (K := K) E ≃ₐ[k] invariantAlgebra (K := K) E where
  toFun f := ⟨fun c => f.val c⁻¹,antipode_mem (K := K) E f⟩
  invFun f := ⟨fun c => f.val c⁻¹,antipode_mem (K := K) E f⟩
  left_inv f := by apply Subtype.ext; funext c; exact congrArg f.val (inv_inv c)
  right_inv f := by apply Subtype.ext; funext c; exact congrArg f.val (inv_inv c)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
theorem antipode_coefficient (f : invariantAlgebra (K := K) E) (c : Labels (K := K) E) :
    (antipode (K := K) E f).val c = f.val c⁻¹ := rfl

/-- True product recovery from same retained one-factor recovery. -/
def pairRecovery : K ⊗[k] (invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) ≃ₐ[K]
    (Labels (K := K) E × Labels (K := K) E → K) :=
  ComponentProductScalar.fieldEquiv (scalarRecoveryEquiv (K := K) E)

def pairCoordinates : (invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) →ₐ[k]
    (Labels (K := K) E × Labels (K := K) E → K) :=
  ComponentMixedScalar.coordinateMap (pairRecovery (K := K) E)

theorem pairCoordinates_injective : Function.Injective (pairCoordinates (K := K) E) :=
  ComponentMixedScalar.coordinateMap_injective (pairRecovery (K := K) E)

theorem pairCoordinates_tmul (f g : invariantAlgebra (K := K) E) (c d : Labels (K := K) E) :
    pairCoordinates (K := K) E (f ⊗ₜ[k] g) (c,d) = f.val c * g.val d := by
  change ComponentProductScalar.fieldEquiv (scalarRecoveryEquiv (K := K) E) (1 ⊗ₜ[k] (f ⊗ₜ[k] g)) (c,d) = _
  rw [ComponentProductScalar.fieldEquiv_tmul,scalarRecoveryEquiv_tmul,scalarRecoveryEquiv_tmul,
    one_mul,one_mul,one_mul]

/-- Entire pair scalar square follows from the invariants. -/
theorem pairRecovery_scalar (σ : K ≃ₐ[k] K)
    (z : K ⊗[k] (invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E))
    (c d : Labels (K := K) E) :
    pairRecovery (K := K) E (TensorFixedScalar.scalarEquiv σ z) (c,d) =
      σ (pairRecovery (K := K) E z (componentMulEquiv E σ c,componentMulEquiv E σ d)) := by
  apply ComponentProductScalar.fieldEquiv_scalar
  intro f c
  rw [scalarRecoveryEquiv_tmul,scalarRecoveryEquiv_tmul,one_mul,one_mul]
  exact congrFun (f.property σ) c

/-- Geometric group product on all coefficients. -/
def splitDelta : (Labels (K := K) E → K) →ₐ[k] (Labels (K := K) E × Labels (K := K) E → K) where
  toFun f p := f (p.1*p.2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- All invariant product coefficients have tensor preimages. -/
theorem deltaPreimage (f : invariantAlgebra (K := K) E) :
    ∃ w, pairCoordinates (K := K) E w = splitDelta (K := K) E f.val := by
  let e := pairRecovery (K := K) E
  let y := splitDelta (K := K) E f.val
  have hf (σ : K ≃ₐ[k] K) : TensorFixedScalar.scalarEquiv σ (e.symm y) = e.symm y := by
    apply e.injective
    funext p
    rcases p with ⟨c,d⟩
    rw [pairRecovery_scalar,e.apply_symm_apply]
    change σ (f.val (componentMulEquiv E σ c * componentMulEquiv E σ d)) = f.val (c*d)
    rw [← map_mul]
    exact congrFun (f.property σ) (c*d)
  obtain ⟨w,hw⟩ := TensorFixedScalar.fixed_tensor_exists (e.symm y) hf
  exact ⟨w,(congrArg e hw).trans (e.apply_symm_apply y)⟩

/-- Comultiplication on same invariant algebra. -/
def delta : invariantAlgebra (K := K) E →ₐ[k]
    (invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) :=
  ComponentProductScalar.liftThrough (pairCoordinates (K := K) E) (pairCoordinates_injective (K := K) E)
    ((splitDelta (K := K) E).comp (invariantAlgebra (K := K) E).val) (deltaPreimage (K := K) E)

theorem delta_coefficient (f : invariantAlgebra (K := K) E) (c d : Labels (K := K) E) :
    pairCoordinates (K := K) E (delta (K := K) E f) (c,d) = f.val (c*d) :=
  congrFun (ComponentProductScalar.liftThrough_apply (pairCoordinates (K := K) E) (pairCoordinates_injective (K := K) E)
    ((splitDelta (K := K) E).comp (invariantAlgebra (K := K) E).val) (deltaPreimage (K := K) E) f) (c,d)

/-- Same counit followed by scalar inclusion. -/
def unitEnd : invariantAlgebra (K := K) E →ₐ[k] invariantAlgebra (K := K) E :=
  ComponentAlgebra.pointOne (counit (K := K) E)

theorem unitEnd_coefficient (f : invariantAlgebra (K := K) E) (c : Labels (K := K) E) :
    (unitEnd (K := K) E f).val c = f.val 1 := counit_coefficient E f

theorem product_operation (f g : invariantAlgebra (K := K) E →ₐ[k] invariantAlgebra (K := K) E)
    (t s : Labels (K := K) E → Labels (K := K) E)
    (hf : ∀ b c, (f b).val c = b.val (t c)) (hg : ∀ b c, (g b).val c = b.val (s c))
    (w : invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) (c : Labels (K := K) E) :
    (Algebra.TensorProduct.productMap f g w).val c = pairCoordinates (K := K) E w (t c,s c) :=
  ComponentCoordinate.productMap_coordinate (invariantAlgebra (K := K) E).val (pairCoordinates (K := K) E)
    (pairCoordinates_tmul (K := K) E) f g t s hf hg w c

/-- Entire left counit equation. -/
theorem delta_counit_left :
    (Algebra.TensorProduct.productMap (unitEnd (K := K) E) (AlgHom.id k (invariantAlgebra (K := K) E))).comp
      (delta (K := K) E) = AlgHom.id k (invariantAlgebra (K := K) E) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply,product_operation E _ _ (fun _ => 1) id (unitEnd_coefficient E) (fun _ _ => rfl),
    delta_coefficient,id_eq,one_mul]
  rfl

/-- Entire right counit equation. -/
theorem delta_counit_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k (invariantAlgebra (K := K) E)) (unitEnd (K := K) E)).comp
      (delta (K := K) E) = AlgHom.id k (invariantAlgebra (K := K) E) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply,product_operation E _ _ id (fun _ => 1) (fun _ _ => rfl) (unitEnd_coefficient E),
    delta_coefficient,id_eq,mul_one]
  rfl

/-- Entire left antipode cancellation. -/
theorem delta_antipode_left :
    (Algebra.TensorProduct.productMap (antipode (K := K) E).toAlgHom (AlgHom.id k (invariantAlgebra (K := K) E))).comp
      (delta (K := K) E) = unitEnd (K := K) E := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply,product_operation E _ _ (fun c : Labels (K := K) E => c⁻¹) id (antipode_coefficient E) (fun _ _ => rfl),
    delta_coefficient,id_eq,inv_mul_cancel]
  exact (unitEnd_coefficient E f c).symm

/-- Entire right antipode cancellation. -/
theorem delta_antipode_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k (invariantAlgebra (K := K) E)) (antipode (K := K) E).toAlgHom).comp
      (delta (K := K) E) = unitEnd (K := K) E := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply,product_operation E _ _ id (fun c : Labels (K := K) E => c⁻¹) (fun _ _ => rfl) (antipode_coefficient E),
    delta_coefficient,id_eq,mul_inv_cancel]
  exact (unitEnd_coefficient E f c).symm


/-- Triple recovery from pair and one-factor equivalences. -/
def tripleRecovery : K ⊗[k] ((invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) ⊗[k]
    invariantAlgebra (K := K) E) ≃ₐ[K] ((Labels (K := K) E × Labels (K := K) E) × Labels (K := K) E → K) :=
  ComponentMixedScalar.fieldEquiv (pairRecovery (K := K) E) (scalarRecoveryEquiv (K := K) E)

def tripleCoordinates : ((invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) ⊗[k]
    invariantAlgebra (K := K) E) →ₐ[k] ((Labels (K := K) E × Labels (K := K) E) × Labels (K := K) E → K) :=
  ComponentMixedScalar.coordinateMap (tripleRecovery (K := K) E)

theorem tripleCoordinates_injective : Function.Injective (tripleCoordinates (K := K) E) :=
  ComponentMixedScalar.coordinateMap_injective (tripleRecovery (K := K) E)

theorem tripleCoordinates_tmul (w : invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E)
    (f : invariantAlgebra (K := K) E) (c d t : Labels (K := K) E) :
    tripleCoordinates (K := K) E (w ⊗ₜ[k] f) ((c,d),t) = pairCoordinates (K := K) E w (c,d) * f.val t := by
  change ComponentMixedScalar.equiv (pairRecovery (K := K) E) (scalarRecoveryEquiv (K := K) E)
    (1 ⊗ₜ[k] (w ⊗ₜ[k] f)) ((c,d),t) = _
  rw [ComponentMixedScalar.equiv_tmul,scalarRecoveryEquiv_tmul,one_mul]
  rfl

/-- Entire left iterated comultiplication retains all triple coefficients. -/
theorem tripleCoordinates_left (w : invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E)
    (c d t : Labels (K := K) E) :
    tripleCoordinates (K := K) E (Algebra.TensorProduct.map (delta (K := K) E) (AlgHom.id k (invariantAlgebra (K := K) E)) w) ((c,d),t) =
      pairCoordinates (K := K) E w (c*d,t) := by
  apply ComponentCoordinate.tensorMap_coordinate (invariantAlgebra (K := K) E).val
    (pairCoordinates (K := K) E) (invariantAlgebra (K := K) E).val (pairCoordinates (K := K) E) (tripleCoordinates (K := K) E)
    (pairCoordinates_tmul (K := K) E) _ (delta (K := K) E) (AlgHom.id k (invariantAlgebra (K := K) E))
    (fun p => p.1*p.2) id _ (fun _ _ => rfl) w (c,d) t
  · intro w f p t
    rcases p with ⟨c,d⟩
    exact tripleCoordinates_tmul E w f c d t
  · intro f p
    rcases p with ⟨c,d⟩
    exact delta_coefficient E f c d

/-- Entire right iteration uses the tensor associator. -/
theorem tripleCoordinates_right (w : invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E)
    (c d t : Labels (K := K) E) :
    tripleCoordinates (K := K) E ((Algebra.TensorProduct.assoc k k k (invariantAlgebra (K := K) E)
      (invariantAlgebra (K := K) E) (invariantAlgebra (K := K) E)).symm
        (Algebra.TensorProduct.map (AlgHom.id k (invariantAlgebra (K := K) E)) (delta (K := K) E) w)) ((c,d),t) =
      pairCoordinates (K := K) E w (c,d*t) :=
  ComponentCoordinate.rightIterate_coordinate (invariantAlgebra (K := K) E).val
    (pairCoordinates (K := K) E) (tripleCoordinates (K := K) E) (pairCoordinates_tmul (K := K) E) (tripleCoordinates_tmul E)
    (delta (K := K) E) (·*·) (delta_coefficient E) w c d t

/-- Entire coassociativity, reflected by injective triple tensor coordinates. -/
theorem delta_coassoc :
    (Algebra.TensorProduct.map (delta (K := K) E) (AlgHom.id k (invariantAlgebra (K := K) E))).comp (delta (K := K) E) =
      (Algebra.TensorProduct.assoc k k k (invariantAlgebra (K := K) E) (invariantAlgebra (K := K) E)
        (invariantAlgebra (K := K) E)).symm.toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k (invariantAlgebra (K := K) E)) (delta (K := K) E)).comp (delta (K := K) E)) := by
  apply AlgHom.ext
  intro f
  apply tripleCoordinates_injective E
  funext p
  rcases p with ⟨⟨c,d⟩,t⟩
  change tripleCoordinates (K := K) E
      (Algebra.TensorProduct.map (delta (K := K) E) (AlgHom.id k (invariantAlgebra (K := K) E)) (delta (K := K) E f)) ((c,d),t) =
    tripleCoordinates (K := K) E ((Algebra.TensorProduct.assoc k k k (invariantAlgebra (K := K) E)
      (invariantAlgebra (K := K) E) (invariantAlgebra (K := K) E)).symm
        (Algebra.TensorProduct.map (AlgHom.id k (invariantAlgebra (K := K) E)) (delta (K := K) E) (delta (K := K) E f))) ((c,d),t)
  rw [tripleCoordinates_left,tripleCoordinates_right,delta_coefficient,delta_coefficient,mul_assoc]

/-- K-linear scalar extension of comultiplication. -/
def deltaBaseChange : K ⊗[k] invariantAlgebra (K := K) E →ₐ[K]
    K ⊗[k] (invariantAlgebra (K := K) E ⊗[k] invariantAlgebra (K := K) E) :=
  Algebra.TensorProduct.map (AlgHom.id K K) (delta (K := K) E)

def splitDeltaField : (Labels (K := K) E → K) →ₐ[K] (Labels (K := K) E × Labels (K := K) E → K) where
  toFun f p := f (p.1*p.2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Entire true field-algebra square. No point-only multiplication certificate. -/
theorem delta_fieldSquare : (pairRecovery (K := K) E).toAlgHom.comp (deltaBaseChange (K := K) E) =
    (splitDeltaField (K := K) E).comp (scalarRecoveryEquiv (K := K) E).toAlgHom := by
  apply AlgHom.ext
  intro z
  funext p
  apply ComponentProductScalar.tensorExtension_square (pairRecovery (K := K) E) (scalarRecoveryEquiv (K := K) E)
    (delta (K := K) E) (fun p => p.1*p.2) _ z p
  intro f p
  change pairCoordinates (K := K) E (delta (K := K) E f) p = scalarRecoveryEquiv (K := K) E (1 ⊗ₜ[k] f) (p.1*p.2)
  rw [delta_coefficient,scalarRecoveryEquiv_tmul,one_mul]

/-- Entire inverse scalar square, retaining the literal old tensor arrays. -/
theorem antipode_scalar (z : K ⊗[k] invariantAlgebra (K := K) E) (c : Labels (K := K) E) :
    scalarRecoveryEquiv (K := K) E
      (Algebra.TensorProduct.map (AlgHom.id k K) (antipode (K := K) E).toAlgHom z) c =
        scalarRecoveryEquiv (K := K) E z c⁻¹ := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | tmul a f => rfl
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]

end LocalDensityMass.ComponentGalois
