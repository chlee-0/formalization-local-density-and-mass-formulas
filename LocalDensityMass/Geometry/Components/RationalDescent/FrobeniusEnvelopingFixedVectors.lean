import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingConilpotence
import LocalDensityMass.Foundations.FiniteGroups.FiniteCoordinateSubcomodule

/-! Nonzero whole-coaction invariants from mixed conilpotence. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingFixedVectors
open FiniteCoordinateSubcomodule FrobeniusEnvelopingAlgebra
universe u
variable {k M V I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  [AddCommGroup V] [Module k V] (F : M →+ M)
variable (ρ : V →ₗ[k] V ⊗[k] (Coordinate k M F))

def action (φ : (Coordinate k M F) →ₗ[k] k) : V →ₗ[k] V := (slice φ).comp ρ

def mixedAction : List ((Coordinate k M F) →ₗ[k] k) → V →ₗ[k] V
  | [] => LinearMap.id
  | φ :: ps => (mixedAction ps).comp (action F ρ φ)

/-- All dual slices detect the entire tensor. -/
theorem tensor_eq_zero (z : V ⊗[k] (Coordinate k M F)) (h : ∀ φ : (Coordinate k M F) →ₗ[k] k, slice φ z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis k (Coordinate k M F)
  apply (TensorProduct.equivFinsuppOfBasisRight (M := V) b).injective
  apply Finsupp.ext
  intro i
  have hh := h (b.coord i)
  change (TensorProduct.rid k V) (TensorProduct.map LinearMap.id (b.coord i) z) = 0 at hh
  simpa only [TensorProduct.equivFinsuppOfBasisRight_apply,LinearMap.lTensor,map_zero,Finsupp.zero_apply] using hh

/-- A genuine counit turns common augmentation-slice zero into whole invariance. -/
theorem invariant_of_actions_zero (ε : (Coordinate k M F) →ₗ[k] k) (h1 : ε 1 = 1)
    (hε : ∀ v, slice ε (ρ v) = v) (v : V)
    (hv : ∀ φ : (Coordinate k M F) →ₗ[k] k, φ 1 = 0 → action F ρ φ v = 0) : ρ v = v ⊗ₜ[k] (1 : (Coordinate k M F)) := by
  apply sub_eq_zero.mp
  apply tensor_eq_zero F
  intro φ
  let ψ : (Coordinate k M F) →ₗ[k] k := φ - (φ 1) • ε
  have hψ : ψ 1 = 0 := by simp [ψ,h1]
  have he (z : V ⊗[k] (Coordinate k M F)) : slice ψ z = slice φ z - φ 1 • slice ε z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]; abel
    | tmul x y => simp [slice_tmul,ψ,sub_smul,smul_smul]
  have hh := hv ψ hψ
  change slice ψ (ρ v) = 0 at hh
  rw [he,hε] at hh
  simpa only [map_sub,slice_tmul] using hh

variable (hρ : ∀ v : V, TensorProduct.map ρ LinearMap.id (ρ v) =
  (TensorProduct.assoc k V (Coordinate k M F) (Coordinate k M F)).symm
    (TensorProduct.map LinearMap.id (FrobeniusEnvelopingGroup.delta k M F).toLinearMap (ρ v)))

include hρ in
/-- Coassociativity intertwines every functional action with coefficient slicing. -/
theorem coaction_action (φ : (Coordinate k M F) →ₗ[k] k) (v : V) :
    ρ (action F ρ φ v) = TensorProduct.map LinearMap.id
      (FrobeniusEnvelopingConilpotence.slice F φ) (ρ v) := by
  have hl (z : V ⊗[k] (Coordinate k M F)) : slice φ (TensorProduct.map ρ LinearMap.id z) = ρ (slice φ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp
  have ha (x : V) (z : (Coordinate k M F) ⊗[k] (Coordinate k M F)) :
      slice φ ((TensorProduct.assoc k V (Coordinate k M F) (Coordinate k M F)).symm (x ⊗ₜ[k] z)) = x ⊗ₜ[k] slice φ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul y z => simp [TensorProduct.tmul_smul]
  have hr (z : V ⊗[k] (Coordinate k M F)) :
      slice φ ((TensorProduct.assoc k V (Coordinate k M F) (Coordinate k M F)).symm
        (TensorProduct.map LinearMap.id (FrobeniusEnvelopingGroup.delta k M F).toLinearMap z)) =
      TensorProduct.map LinearMap.id (FrobeniusEnvelopingConilpotence.slice F φ) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp [ha,FrobeniusEnvelopingConilpotence.slice]
  exact (hl (ρ v)).symm.trans ((congrArg (slice φ) (hρ v)).trans (hr (ρ v)))

include hρ in
theorem coaction_mixed (ps : List ((Coordinate k M F) →ₗ[k] k)) (v : V) :
    ρ (mixedAction F ρ ps v) =
      TensorProduct.map LinearMap.id (FrobeniusEnvelopingConilpotence.mixedSlice F ps) (ρ v) := by
  induction ps generalizing v with
  | nil => simp [mixedAction,FrobeniusEnvelopingConilpotence.mixedSlice]
  | cons φ ps ih =>
    change ρ (mixedAction F ρ ps (action F ρ φ v)) = _
    rw [ih,coaction_action F ρ hρ]
    change TensorProduct.map LinearMap.id _ (TensorProduct.map LinearMap.id _ (ρ v)) = _
    rw [← LinearMap.comp_apply,← TensorProduct.map_comp]
    rfl

variable (b : Module.Basis I k M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
include b hF in
/-- Every tensor has ONE coefficient bound for all mixed lists. -/
theorem tensor_bound (z : V ⊗[k] (Coordinate k M F)) : ∃ n : ℕ,
    ∀ ps : List ((Coordinate k M F) →ₗ[k] k), n < ps.length → (∀ φ ∈ ps, φ 1 = 0) →
      TensorProduct.map LinearMap.id (FrobeniusEnvelopingConilpotence.mixedSlice F ps) z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,fun _ _ _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨max m n,fun ps hp hs => by rw [map_add,hm ps (lt_of_le_of_lt (le_max_left _ _) hp) hs,
      hn ps (lt_of_le_of_lt (le_max_right _ _) hp) hs,add_zero]⟩
  | tmul v x =>
    obtain ⟨n,hn⟩ := FrobeniusEnvelopingConilpotence.exists_mixed_bound F b hF x
    exact ⟨n,fun ps hp hs => by simp [hn ps hp hs]⟩

/-- Descending in a bound constructs a common zero vector,not separate eigenvectors. -/
theorem invariant_from_bound (ε : (Coordinate k M F) →ₗ[k] k) (h1 : ε 1 = 1)
    (hε : ∀ v, slice ε (ρ v) = v) (n : ℕ) (v : V) (hv : v ≠ 0)
    (hb : ∀ ps : List ((Coordinate k M F) →ₗ[k] k), n < ps.length → (∀ φ ∈ ps, φ 1 = 0) →
      mixedAction F ρ ps v = 0) : ∃ w : V, w ≠ 0 ∧ ρ w = w ⊗ₜ[k] (1 : (Coordinate k M F)) := by
  classical
  induction n generalizing v with
  | zero =>
    refine ⟨v,hv,invariant_of_actions_zero F ρ ε h1 hε v ?_⟩
    intro φ hφ
    have h := hb [φ] (by simp) (by simpa using hφ)
    simpa [mixedAction] using h
  | succ n ih =>
    by_cases ha : ∀ φ : (Coordinate k M F) →ₗ[k] k, φ 1 = 0 → action F ρ φ v = 0
    · exact ⟨v,hv,invariant_of_actions_zero F ρ ε h1 hε v ha⟩
    · push_neg at ha
      obtain ⟨φ,hφ,hnz⟩ := ha
      apply ih (action F ρ φ v) hnz
      intro ps hp hs
      exact hb (φ::ps) (by simpa using hp) (by simpa using And.intro hφ hs)

include hρ b hF in
/-- Every nonzero comodule supplies an nonzero whole invariant. -/
theorem exists_invariant [Nontrivial V] (ε : (Coordinate k M F) →ₗ[k] k) (h1 : ε 1 = 1)
    (hε : ∀ v, slice ε (ρ v) = v) : ∃ v : V, v ≠ 0 ∧ ρ v = v ⊗ₜ[k] (1 : (Coordinate k M F)) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨n,hn⟩ := tensor_bound F b hF (ρ v)
  apply invariant_from_bound F ρ ε h1 hε n v hv
  intro ps hp hs
  have h := (coaction_mixed F ρ hρ ps v).trans (hn ps hp hs)
  have hc := congrArg (slice ε) h
  simpa only [hε,map_zero] using hc
end LocalDensityMass.FrobeniusEnvelopingFixedVectors
