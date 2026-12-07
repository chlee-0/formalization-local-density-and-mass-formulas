import LocalDensityMass.Foundations.FlatDescent.TensorFunctionalSlice
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Whole coaction invariants and their scalar kernel comparison.
Geometric fixed vectors descend through the coaction equations, rather than
through the base field's rational points. -/
noncomputable section
open TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V]

/-- The trivial coaction retains the unit of the coordinate algebra. -/
def trivial : V →ₗ[k] V ⊗[k] R := (TensorProduct.mk k V R).flip 1

@[simp] theorem trivial_apply (v : V) : trivial (R := R) v = v ⊗ₜ[k] (1 : R) := rfl

/-- ALL coaction equations, before any receiving-algebra evaluation. -/
def defect (δ : V →ₗ[k] V ⊗[k] R) : V →ₗ[k] V ⊗[k] R := δ - trivial

/-- The invariant subspace is the kernel of the entire coaction defect. -/
def space (δ : V →ₗ[k] V ⊗[k] R) : Submodule k V := LinearMap.ker (defect δ)

@[simp] theorem mem_space (δ : V →ₗ[k] V ⊗[k] R) (v : V) :
    v ∈ space δ ↔ δ v = v ⊗ₜ[k] (1 : R) := by
  simp [space,defect,sub_eq_zero]

variable (K : Type u) [Field K] [Algebra k K]

/-- K-linear extension of the whole defect, with no point certificate. -/
def scalarDefect (δ : V →ₗ[k] V ⊗[k] R) :
    K ⊗[k] V →ₗ[K] K ⊗[k] (V ⊗[k] R) := AlgebraTensorModule.lTensor K K (defect δ)

/-- Field flatness identifies the whole invariant kernels, retaining
all scalar tensors and the canonical subtype inclusion. -/
def kernelEquiv (δ : V →ₗ[k] V ⊗[k] R) :
    K ⊗[k] space δ ≃ₗ[K] LinearMap.ker (scalarDefect K δ) :=
  LinearMap.tensorKerEquiv K K (defect δ)

@[simp] theorem kernelEquiv_tmul (δ : V →ₗ[k] V ⊗[k] R) (a : K) (v : space δ) :
    (kernelEquiv K δ (a ⊗ₜ[k] v)).val = a ⊗ₜ[k] v.val := rfl

/-- A nonzero vector in the extended kernel forces a nonzero invariant
over the base field. No finite/algebraic extension premise is needed. -/
theorem nonzero_descends (δ : V →ₗ[k] V ⊗[k] R)
    (h : ∃ z : K ⊗[k] V, z ≠ 0 ∧ scalarDefect K δ z = 0) :
    ∃ v : V, v ≠ 0 ∧ δ v = v ⊗ₜ[k] (1 : R) := by
  by_contra hn
  have hinj : Function.Injective (defect δ) := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro v hv
    have he : δ v = v ⊗ₜ[k] (1 : R) := (mem_space δ v).mp hv
    have h0 : v = 0 := by
      by_contra hv0
      exact hn ⟨v,hv0,he⟩
    simpa only [Submodule.mem_bot] using h0
  obtain ⟨z,hz,he⟩ := h
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := K) (defect δ) hinj
  exact hz (hi (he.trans (map_zero _).symm))

variable {K}

/-- Evaluation of every coaction coefficient at a point. -/
def evaluate (p : R →ₐ[k] K) : V ⊗[k] R →ₗ[k] K ⊗[k] V :=
  (TensorProduct.comm k V K).toLinearMap.comp (TensorProduct.map LinearMap.id p.toLinearMap)

/-- K-linear contraction of the whole extended tensor. -/
def scalarEvaluate (p : R →ₐ[k] K) : K ⊗[k] (V ⊗[k] R) →ₗ[K] K ⊗[k] V :=
  (evaluate p).liftBaseChange K

/-- Point operator induced by the displayed coaction. -/
def operator (δ : V →ₗ[k] V ⊗[k] R) (p : R →ₐ[k] K) : Module.End K (K ⊗[k] V) :=
  ((evaluate p).comp δ).liftBaseChange K

/-- The full scalar defect specializes to the point-action difference. -/
theorem evaluate_defect (δ : V →ₗ[k] V ⊗[k] R) (p : R →ₐ[k] K) (z : K ⊗[k] V) :
    scalarEvaluate p (scalarDefect K δ z) = operator δ p z-z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_sub_add_comm]
  | tmul a v =>
    simp [scalarEvaluate,scalarDefect,operator,defect,evaluate,trivial,
      LinearMap.liftBaseChange_tmul,TensorProduct.smul_tmul']

/-- All first-factor linear coefficients of the coaction tensor. -/
def coefficient (φ : V →ₗ[k] k) : V ⊗[k] R →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap.comp (TensorProduct.map φ LinearMap.id)

/-- Every coefficient evaluation is the corresponding functional contraction
of the entire scalar-evaluated vector. -/
theorem coefficient_evaluate (φ : V →ₗ[k] k) (f : K ⊗[k] R →ₐ[K] K)
    (w : K ⊗[k] (V ⊗[k] R)) :
    f (AlgebraTensorModule.lTensor K K (coefficient φ) w) =
      FiniteCoordinateSubcomodule.slice φ
        (scalarEvaluate ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight) w) := by
  have hf (a : K) (r : R) : f (a ⊗ₜ[k] r) = a * f (1 ⊗ₜ[k] r) := by
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
      (map_smul f a ((1 : K) ⊗ₜ[k] r))
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul v r =>
      simp [coefficient,scalarEvaluate,evaluate,LinearMap.liftBaseChange_tmul,
        TensorProduct.tmul_smul,TensorProduct.smul_tmul']
      rw [hf,smul_mul_assoc]

variable (K)

/-- Every linear coefficient detects the entire extended tensor. -/
theorem eq_zero_of_coefficients (w : K ⊗[k] (V ⊗[k] R))
    (h : ∀ φ : V →ₗ[k] k, AlgebraTensorModule.lTensor K K (coefficient φ) w = 0) : w = 0 := by
  let e : K ⊗[k] (V ⊗[k] R) ≃ₗ[k] (K ⊗[k] R) ⊗[k] V :=
    (TensorProduct.congr (LinearEquiv.refl k K) (TensorProduct.comm k V R)).trans
      (TensorProduct.assoc k K R V).symm
  have he (φ : V →ₗ[k] k) : FiniteCoordinateSubcomodule.slice φ (e w) =
      AlgebraTensorModule.lTensor K K (coefficient φ) w := by
    clear h
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
      | tmul v r => simp [e,coefficient,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
  apply e.injective
  rw [map_zero]
  let b := Module.Free.chooseBasis k V
  apply (TensorProduct.equivFinsuppOfBasisRight (M := K ⊗[k] R) b).injective
  apply Finsupp.ext
  intro i
  have hh := (he (b.coord i)).trans (h (b.coord i))
  change (TensorProduct.rid k (K ⊗[k] R))
    (TensorProduct.map LinearMap.id (b.coord i) (e w)) = 0 at hh
  simpa only [TensorProduct.equivFinsuppOfBasisRight_apply,LinearMap.lTensor,map_zero,Finsupp.zero_apply] using hh

/-- Geometric points detect the entire extended coaction tensor, using
reducedness and finite type of the coordinate algebra. -/
theorem eq_zero_of_evaluations [IsAlgClosed K] [Algebra.FiniteType k R]
    [IsReduced (K ⊗[k] R)] (w : K ⊗[k] (V ⊗[k] R))
    (h : ∀ p : R →ₐ[k] K, scalarEvaluate p w = 0) : w = 0 := by
  apply eq_zero_of_coefficients K w
  intro φ
  apply IsNilpotent.eq_zero
  apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := K)
  intro f
  rw [coefficient_evaluate, h, map_zero]

/-- A vector fixed by ALL geometric points lies in the literal scalar kernel,
not just in a pointwise matrix fixed space. -/
theorem scalarDefect_eq_zero_of_fixed [IsAlgClosed K] [Algebra.FiniteType k R]
    [IsReduced (K ⊗[k] R)] (δ : V →ₗ[k] V ⊗[k] R) (z : K ⊗[k] V)
    (h : ∀ p : R →ₐ[k] K, operator δ p z = z) : scalarDefect K δ z = 0 := by
  apply eq_zero_of_evaluations K
  intro p
  rw [evaluate_defect,h,sub_self]

/-- Nonzero common geometric fixed vectors descend to nonzero base field
whole-coaction invariants, with no supplied invariant vector. -/
theorem invariant_of_geometric_fixed [IsAlgClosed K] [Algebra.FiniteType k R]
    [IsReduced (K ⊗[k] R)] (δ : V →ₗ[k] V ⊗[k] R)
    (h : ∃ z : K ⊗[k] V, z ≠ 0 ∧ ∀ p : R →ₐ[k] K, operator δ p z = z) :
    ∃ v : V, v ≠ 0 ∧ δ v = v ⊗ₜ[k] (1 : R) := by
  obtain ⟨z,hz,hp⟩ := h
  exact nonzero_descends K δ ⟨z,hz,scalarDefect_eq_zero_of_fixed K δ z hp⟩
end LocalDensityMass.CoactionInvariants
