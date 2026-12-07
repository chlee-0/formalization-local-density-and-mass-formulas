import LocalDensityMass.Foundations.GroupSchemes.CommutingEndomorphismLine
import LocalDensityMass.Foundations.FiniteGroups.FiniteCoordinateSubcomodule

/-! Whole character lines from cocommutative coactions over a closed field.
ALL coefficient functionals act;no field-point detection or eigenbasis input. -/
noncomputable section
open Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.CocommutativeComodule
open FiniteCoordinateSubcomodule
variable {k C V : Type u} [Field k] [AddCommGroup C] [Module k C]
  [AddCommGroup V] [Module k V]

/-- Entire right-functional separation,without a finite coordinate assumption. -/
theorem tensor_eq_zero (z : V ⊗[k] C)
    (hz : ∀ φ : C →ₗ[k] k, slice φ z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis k C
  apply (TensorProduct.equivFinsuppOfBasisRight (M := V) b).injective
  apply Finsupp.ext
  intro i
  have h := hz (b.coord i)
  change (TensorProduct.rid k V) (TensorProduct.map LinearMap.id (b.coord i) z) = 0 at h
  simpa only [TensorProduct.equivFinsuppOfBasisRight_apply,LinearMap.lTensor,map_zero,
    Finsupp.zero_apply] using h

/-- The whole coefficient operator. -/
def action (δ : V →ₗ[k] V ⊗[k] C) (φ : C →ₗ[k] k) : Module.End k V :=
  (slice φ).comp δ

theorem slice_map (δ : V →ₗ[k] V ⊗[k] C) (φ : C →ₗ[k] k) (z : V ⊗[k] C) :
    slice φ (TensorProduct.map δ LinearMap.id z) = δ (slice φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp

theorem double_slice_assoc (φ ψ : C →ₗ[k] k) (v : V) (z : C ⊗[k] C) :
    slice φ (slice ψ ((TensorProduct.assoc k V C C).symm (v ⊗ₜ[k] z))) =
      φ (slice ψ z) • v := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy,add_smul]
  | tmul x y => simp [smul_smul,mul_comm]

variable (Δ : C →ₗ[k] C ⊗[k] C)
  (hcomm : ∀ c, TensorProduct.comm k C C (Δ c) = Δ c)
  (δ : V →ₗ[k] V ⊗[k] C)
  (hco : ∀ v, TensorProduct.map δ LinearMap.id (δ v) =
    (TensorProduct.assoc k V C C).symm (TensorProduct.map LinearMap.id Δ (δ v)))

include hcomm in
theorem scalar_pair_comm (φ ψ : C →ₗ[k] k) (c : C) :
    φ (slice ψ (Δ c)) = ψ (slice φ (Δ c)) := by
  have h (z : C ⊗[k] C) : φ (slice ψ z) =
      ψ (slice φ (TensorProduct.comm k C C z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp [mul_comm]
  simpa only [hcomm] using h (Δ c)

include hcomm hco in
/-- Entire coassociativity and cocommutativity make all dual operators commute. -/
theorem actions_commute (φ ψ : C →ₗ[k] k) : Commute (action δ φ) (action δ ψ) := by
  change (action δ φ) * (action δ ψ) = (action δ ψ) * (action δ φ)
  ext v
  change slice φ (δ (slice ψ (δ v))) = slice ψ (δ (slice φ (δ v)))
  rw [← slice_map δ ψ,← slice_map δ φ,hco]
  have h (z : V ⊗[k] C) :
      slice φ (slice ψ ((TensorProduct.assoc k V C C).symm
        (TensorProduct.map LinearMap.id Δ z))) =
      slice ψ (slice φ ((TensorProduct.assoc k V C C).symm
        (TensorProduct.map LinearMap.id Δ z))) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp only [TensorProduct.map_tmul,LinearMap.id_apply,
        double_slice_assoc,scalar_pair_comm Δ hcomm φ ψ y]
  exact h (δ v)

/-- All common eigen-equations reconstruct ONE whole pure coaction tensor. -/
theorem pure_of_eigenvector (v : V) (hv : v ≠ 0)
    (he : ∀ φ : C →ₗ[k] k, ∃ c : k, action δ φ v = c • v) :
    ∃ a : C, δ v = v ⊗ₜ[k] a := by
  obtain ⟨α,hα⟩ := Module.Projective.exists_dual_eq_one k hv
  let left : V ⊗[k] C →ₗ[k] C :=
    (TensorProduct.lid k C).toLinearMap.comp (TensorProduct.map α LinearMap.id)
  have hl (x : V) (y : C) : left (x ⊗ₜ[k] y) = α x • y := by simp [left]
  have hs (φ : C →ₗ[k] k) (z : V ⊗[k] C) : φ (left z) = α (slice φ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp [hl,smul_eq_mul,mul_comm]
  refine ⟨left (δ v),sub_eq_zero.mp (tensor_eq_zero _ ?_)⟩
  intro φ
  obtain ⟨c,hc⟩ := he φ
  change slice φ (δ v) = c • v at hc
  rw [map_sub,slice_tmul,hs,hc,map_smul,hα,smul_eq_mul,mul_one,sub_self]

variable (ε : C →ₗ[k] k) (hcu : ∀ v, slice ε (δ v) = v)

include hco hcu in
/-- An nonzero pure coaction forces its coefficient to be group-like. -/
theorem pure_coefficient (v : V) (hv : v ≠ 0) (a : C)
    (ha : δ v = v ⊗ₜ[k] a) : Δ a = a ⊗ₜ[k] a ∧ ε a = 1 := by
  obtain ⟨α,hα⟩ := Module.Projective.exists_dual_eq_one k hv
  have h := hco v
  rw [ha,TensorProduct.map_tmul,LinearMap.id_apply,ha,TensorProduct.map_tmul,
    LinearMap.id_apply] at h
  have hh := congrArg (fun z => (TensorProduct.lid k (C ⊗[k] C))
    (TensorProduct.map α LinearMap.id ((TensorProduct.assoc k V C C) z))) h
  have hd : Δ a = a ⊗ₜ[k] a := by simpa [hα] using hh.symm
  have he := congrArg α (hcu v)
  rw [ha,slice_tmul,map_smul,hα,smul_eq_mul,mul_one] at he
  exact ⟨hd,he⟩

include hcomm hco hcu in
/-- The common eigenvector,whole character coefficient and both coalgebra laws
are OUTPUTS. Only the full coaction and laws are inputs. -/
theorem exists_character_line [IsAlgClosed k] [Module.Finite k V] [Nontrivial V] :
    ∃ v : V, ∃ a : C, v ≠ 0 ∧ δ v = v ⊗ₜ[k] a ∧
      Δ a = a ⊗ₜ[k] a ∧ ε a = 1 := by
  obtain ⟨v,hv,he⟩ := CommutingEndomorphism.exists_eigenvector (action δ)
    (actions_commute Δ hcomm δ hco)
  obtain ⟨a,ha⟩ := pure_of_eigenvector δ v hv he
  exact ⟨v,a,hv,ha,pure_coefficient Δ δ hco ε hcu v hv a ha⟩
end LocalDensityMass.CocommutativeComodule
