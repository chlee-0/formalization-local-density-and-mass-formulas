import LocalDensityMass.Foundations.HopfAlgebras.CocommutativeComoduleLine

/-! Character lines from symmetry on the coaction image only.
No cocommutativity of the entire coordinate coalgebra is required. -/
noncomputable section
open Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.ComoduleImage
open FiniteCoordinateSubcomodule CocommutativeComodule
variable {k C V : Type u} [Field k] [AddCommGroup C] [Module k C]
  [AddCommGroup V] [Module k V]

/-- Swapping only the two coefficient factors exchanges the contractions. -/
theorem double_slice_flip (φ ψ : C →ₗ[k] k) (z : V ⊗[k] (C ⊗[k] C)) :
    slice φ (slice ψ ((TensorProduct.assoc k V C C).symm z)) =
      slice ψ (slice φ ((TensorProduct.assoc k V C C).symm
        (TensorProduct.map LinearMap.id (TensorProduct.comm k C C).toLinearMap z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul x y => simp [smul_smul,mul_comm]

variable (Δ : C →ₗ[k] C ⊗[k] C) (δ : V →ₗ[k] V ⊗[k] C)
  (hco : ∀ v, TensorProduct.map δ LinearMap.id (δ v) =
    (TensorProduct.assoc k V C C).symm (TensorProduct.map LinearMap.id Δ (δ v)))
  (hsym : ∀ v, TensorProduct.map LinearMap.id (TensorProduct.comm k C C).toLinearMap
    (TensorProduct.map LinearMap.id Δ (δ v)) = TensorProduct.map LinearMap.id Δ (δ v))

include hco hsym

/-- Image symmetry and whole coassociativity make ALL dual-functional operators commute. -/
theorem actions_commute (φ ψ : C →ₗ[k] k) : Commute (action δ φ) (action δ ψ) := by
  ext v
  change slice φ (δ (slice ψ (δ v))) = slice ψ (δ (slice φ (δ v)))
  rw [← slice_map δ ψ,← slice_map δ φ,hco]
  exact (double_slice_flip φ ψ _).trans (congrArg
    (fun z => slice ψ (slice φ ((TensorProduct.assoc k V C C).symm z))) (hsym v))

/-- Common eigenvector and full character coefficient for the coaction. -/
theorem exists_character_line [IsAlgClosed k] [Module.Finite k V] [Nontrivial V]
    (ε : C →ₗ[k] k) (hcu : ∀ v, slice ε (δ v) = v) :
    ∃ v : V, ∃ a : C, v ≠ 0 ∧ δ v = v ⊗ₜ[k] a ∧
      Δ a = a ⊗ₜ[k] a ∧ ε a = 1 := by
  obtain ⟨v,hv,he⟩ := CommutingEndomorphism.exists_eigenvector (action δ)
    (actions_commute Δ δ hco hsym)
  obtain ⟨a,ha⟩ := pure_of_eigenvector δ v hv he
  exact ⟨v,a,hv,ha,pure_coefficient Δ δ hco ε hcu v hv a ha⟩
end LocalDensityMass.ComoduleImage
