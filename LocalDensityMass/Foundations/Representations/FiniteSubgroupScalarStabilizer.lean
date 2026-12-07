import LocalDensityMass.Foundations.Representations.FiniteSubgroupStabilizer

/-! The finite entire ideal criterion is the scalar-subspace
stabilizer over every commutative receiving algebra. Field flatness is only
used over the base field, not assumed of an arbitrary scheme Gamma. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteSubgroupStabilizer
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  (φ : R →ₐ[k] S) [IsMonHom (affineMap φ)] [Algebra.FiniteType k R]
  (T : Type u) [CommRing T] [Algebra k T]

/-- The literal scalar-extended ideal-subspace inclusion. -/
def scalarInclusion : T ⊗[k] idealSpace φ →ₗ[T] T ⊗[k] carrier φ :=
  AlgebraTensorModule.lTensor T T (idealSpace φ).subtype
/-- The entire scalar-extended restriction of coordinate functions to N. -/
def scalarRestriction : T ⊗[k] carrier φ →ₗ[T] T ⊗[k] S :=
  AlgebraTensorModule.lTensor T T (restriction φ)

/-- Kernel equivalence for every receiving algebra, including zero and
nonreduced ones, from flatness over the base field. -/
def scalarKernelEquiv : T ⊗[k] idealSpace φ ≃ₗ[T] LinearMap.ker (scalarRestriction φ T) :=
  LinearMap.tensorKerEquiv T T (restriction φ)

omit [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
theorem scalarKernelEquiv_val (w : T ⊗[k] idealSpace φ) :
    (scalarKernelEquiv φ T w).val = scalarInclusion φ T w := by
  change (LinearMap.tensorKerEquiv T T (restriction φ) w).val = _
  exact (congrArg Subtype.val (LinearMap.tensorKerEquiv_apply T T (restriction φ) w)).trans
    (LinearMap.tensorKer_coe T T (restriction φ) w)

omit [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
theorem scalar_mem_iff (z : T ⊗[k] carrier φ) :
    z ∈ LinearMap.range (scalarInclusion φ T) ↔ scalarRestriction φ T z = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    have h := (scalarKernelEquiv φ T w).property
    change scalarRestriction φ T (scalarKernelEquiv φ T w).val = 0 at h
    rwa [scalarKernelEquiv_val] at h
  · intro hz
    refine ⟨(scalarKernelEquiv φ T).symm ⟨z,hz⟩,?_⟩
    simpa only [scalarKernelEquiv_val] using
      congrArg Subtype.val ((scalarKernelEquiv φ T).apply_symm_apply ⟨z,hz⟩)

/-- Full coefficient evaluation of the constructed finite coaction. -/
def evaluate (f : R →ₐ[k] T) : carrier φ ⊗[k] R →ₗ[k] T ⊗[k] carrier φ :=
  (TensorProduct.comm k (carrier φ) T).toLinearMap.comp
    (TensorProduct.map LinearMap.id f.toLinearMap)
/-- The T-linear right-translation operator on the same finite carrier. -/
def operator (f : R →ₐ[k] T) : Module.End T (T ⊗[k] carrier φ) :=
  ((evaluate φ T f).comp (coaction φ)).liftBaseChange T

omit [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
/-- All translated coefficients agree with the scalar action and
restriction. This is an entire tensor equation. -/
theorem restriction_evaluate (f : R →ₐ[k] T) (z : carrier φ ⊗[k] R) :
    scalarRestriction φ T (evaluate φ T f z) = TensorProduct.comm k S T
      (Algebra.TensorProduct.map φ f (TensorProduct.map (carrier φ).subtype LinearMap.id z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v r => simp [scalarRestriction,evaluate,restriction]

omit [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
theorem restriction_operator (f : R →ₐ[k] T) (v : carrier φ) :
    scalarRestriction φ T (operator φ T f (1 ⊗ₜ[k] v)) =
      TensorProduct.comm k S T (translated φ f v.val) := by
  simp only [operator,LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply,
    restriction_evaluate,coaction_spec,translated,AlgHom.comp_apply]

omit [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
/-- Preserving the whole scalar-extended subspace is exactly the finite full
translated-ideal equation, not merely a condition on kappa-valued vectors. -/
theorem preserves_iff (f : R →ₐ[k] T) :
    (∀ z : T ⊗[k] idealSpace φ,
      operator φ T f (scalarInclusion φ T z) ∈ LinearMap.range (scalarInclusion φ T)) ↔
    (∀ w : idealSpace φ, translated φ f w.val.val = 0) := by
  constructor
  · intro h w
    have hz := (scalar_mem_iff φ T _).mp (h (1 ⊗ₜ[k] w))
    change scalarRestriction φ T (operator φ T f (1 ⊗ₜ[k] w.val)) = 0 at hz
    rw [restriction_operator] at hz
    exact (TensorProduct.comm k S T).injective (hz.trans (map_zero _).symm)
  · intro h z
    apply (scalar_mem_iff φ T _).mpr
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]
    | tmul a w =>
      change scalarRestriction φ T (operator φ T f (a ⊗ₜ[k] w.val)) = 0
      rw [show a ⊗ₜ[k] w.val = a • ((1 : T) ⊗ₜ[k] w.val) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
      rw [map_smul,map_smul,restriction_operator,h w,map_zero,smul_zero]

/-- The exact whole scalar-subspace stabilizer over every receiving algebra. -/
theorem scalar_stabilizer_iff (hφ : Function.Surjective φ) (f : R →ₐ[k] T) :
    (∀ z : T ⊗[k] idealSpace φ,
      operator φ T f (scalarInclusion φ T z) ∈ LinearMap.range (scalarInclusion φ T)) ↔
    ideal φ ≤ RingHom.ker f.toRingHom :=
  (preserves_iff φ T f).trans (finite_stabilizer_iff φ hφ f)
end LocalDensityMass.FiniteSubgroupStabilizer
