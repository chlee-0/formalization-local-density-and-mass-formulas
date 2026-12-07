import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingPrimitiveRecovery
import LocalDensityMass.Foundations.FlatDescent.TensorFunctionalSlice

/-! Finite word coalgebra cuts and nilpotent mixed augmentation slices.
No finite Frobenius-stable closure or finite-dimensional primitive module. -/
noncomputable section
open scoped BigOperators TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingConilpotence
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingSpanning
  FrobeniusEnvelopingWordCoordinates FrobeniusEnvelopingPrimitiveRecovery
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (b : Module.Basis I k M)
local instance : DecidableEq I := Classical.decEq I

def bounded (n : ℕ) : Submodule k (Coordinate k M F) :=
  Submodule.span k {x | ∃ s : Finset I, s.card ≤ n ∧ basisWord F b s = x}

theorem word_mem_bounded (s : Finset I) (n : ℕ) (h : s.card ≤ n) :
    basisWord F b s ∈ bounded F b n := Submodule.subset_span ⟨s,h,rfl⟩

theorem bounded_mono {m n : ℕ} (h : m ≤ n) : bounded F b m ≤ bounded F b n :=
  Submodule.span_mono (by rintro x ⟨s,hs,rfl⟩; exact ⟨s,hs.trans h,rfl⟩)

/-- Right contraction of the same whole coproduct. -/
def slice (φ : Coordinate k M F →ₗ[k] k) : Coordinate k M F →ₗ[k] Coordinate k M F :=
  (FiniteCoordinateSubcomodule.slice φ).comp (FrobeniusEnvelopingGroup.delta k M F).toLinearMap

theorem slice_word (φ : Coordinate k M F →ₗ[k] k) (s : Finset I) :
    slice F φ (basisWord F b s) =
      ∑ t ∈ s.powerset, φ (basisWord F b t) • basisWord F b (s \ t) := by
  simp only [slice,LinearMap.comp_apply,AlgHom.toLinearMap_apply,delta_word,map_sum,
    FiniteCoordinateSubcomodule.slice_tmul]

/-- Every augmentation-functional contraction lowers the degree bound. -/
theorem slice_lower (φ : Coordinate k M F →ₗ[k] k) (hφ : φ 1 = 0)
    (n : ℕ) {x : Coordinate k M F} (hx : x ∈ bounded F b (n+1)) :
    slice F φ x ∈ bounded F b n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl⟩ := hx
    rw [slice_word]
    apply Submodule.sum_mem
    intro t ht
    by_cases he : t = ∅
    · subst t
      simp only [basisWord,Finset.prod_empty,hφ,zero_smul]
      exact Submodule.zero_mem _
    · have hts : t ⊆ s := Finset.mem_powerset.mp ht
      have hc := Finset.card_sdiff_add_card_eq_card hts
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      exact Submodule.smul_mem _ _ (word_mem_bounded F b (s \ t) n (by omega))
  | zero => simpa only [map_zero] using (bounded F b n).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (bounded F b n).add_mem hx hy
  | smul c x _ hx => simpa only [map_smul] using (bounded F b n).smul_mem c hx

theorem slice_zero (φ : Coordinate k M F →ₗ[k] k) (hφ : φ 1 = 0)
    {x : Coordinate k M F} (hx : x ∈ bounded F b 0) : slice F φ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl⟩ := hx
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    simp [basisWord,slice,Algebra.TensorProduct.one_def,
      FiniteCoordinateSubcomodule.slice_tmul,hφ]
  | zero => exact map_zero _
  | add x y _ _ hx hy => simp only [map_add,hx,hy,add_zero]
  | smul c x _ hx => simp only [map_smul,hx,smul_zero]

/-- The list may contain DIFFERENT linear functionals in every position. -/
def mixedSlice : List (Coordinate k M F →ₗ[k] k) → Coordinate k M F →ₗ[k] Coordinate k M F
  | [] => LinearMap.id
  | φ :: ps => (mixedSlice ps).comp (slice F φ)

theorem mixedSlice_kills (ps : List (Coordinate k M F →ₗ[k] k))
    (hps : ∀ φ ∈ ps, φ 1 = 0) (n : ℕ) (hn : n < ps.length)
    {x : Coordinate k M F} (hx : x ∈ bounded F b n) : mixedSlice F ps x = 0 := by
  induction ps generalizing n x with
  | nil => simp only [List.length_nil] at hn; omega
  | cons φ ps ih =>
    have hφ : φ 1 = 0 := hps φ (by simp)
    have ht : ∀ ψ ∈ ps, ψ 1 = 0 := fun ψ hψ => hps ψ (by simp [hψ])
    change mixedSlice F ps (slice F φ x) = 0
    cases n with
    | zero => rw [slice_zero F b φ hφ hx,map_zero]
    | succ n => exact ih ht n (by simpa using hn) (slice_lower F b φ hφ n hx)

variable (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
include hF in
/-- Every element has a finite degree bound,even with an infinite basis. -/
theorem exists_bound (x : Coordinate k M F) : ∃ n, x ∈ bounded F b n := by
  have hx : x ∈ Submodule.span k (Set.range (basisWord F b)) := by
    rw [span_basisWord F hF b]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨s,rfl⟩ := hx; exact ⟨s.card,word_mem_bounded F b s _ le_rfl⟩
  | zero => exact ⟨0,(bounded F b 0).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨max m n,(bounded F b (max m n)).add_mem
      (bounded_mono F b (le_max_left m n) hm) (bounded_mono F b (le_max_right m n) hn)⟩
  | smul c x _ hx => obtain ⟨n,hn⟩ := hx; exact ⟨n,(bounded F b n).smul_mem c hn⟩

include hF b in
/-- Coalgebra conilpotence, with ONE bound working for all mixed slices. -/
theorem exists_mixed_bound (x : Coordinate k M F) :
    ∃ n : ℕ, ∀ ps : List (Coordinate k M F →ₗ[k] k), n < ps.length →
      (∀ φ ∈ ps, φ 1 = 0) → mixedSlice F ps x = 0 := by
  obtain ⟨n,hn⟩ := exists_bound F b hF x
  exact ⟨n,fun ps hp hps => mixedSlice_kills F b ps hps n hp hn⟩

/-- A finite coalgebra cut is only a LINEAR span;no F-stable algebra is asserted. -/
def cut (s : Finset I) : Submodule k (Coordinate k M F) :=
  Submodule.span k (basisWord F b '' (↑s.powerset : Set (Finset I)))

theorem word_mem_cut {s t : Finset I} (ht : t ⊆ s) : basisWord F b t ∈ cut F b s :=
  Submodule.subset_span ⟨t,Finset.mem_powerset.mpr ht,rfl⟩

theorem cut_finite (s : Finset I) : Module.Finite k (cut F b s) :=
  Module.Finite.span_of_finite k (s.powerset.finite_toSet.image (basisWord F b))

theorem cut_le_bounded (s : Finset I) : cut F b s ≤ bounded F b s.card := by
  apply Submodule.span_le.mpr
  rintro x ⟨t,ht,rfl⟩
  exact word_mem_bounded F b t s.card (Finset.card_le_card (Finset.mem_powerset.mp ht))

/-- Entire coproducts have preimages in the tensor square of the same finite cut. -/
theorem cut_delta (s : Finset I) {x : Coordinate k M F} (hx : x ∈ cut F b s) :
    FrobeniusEnvelopingGroup.delta k M F x ∈
      LinearMap.range (TensorProduct.map (cut F b s).subtype (cut F b s).subtype) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,rfl⟩ := hx
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    rw [delta_word]
    apply Submodule.sum_mem
    intro v hv
    have hvs : v ⊆ s := (Finset.mem_powerset.mp hv).trans hts
    have hds : t \ v ⊆ s := Finset.sdiff_subset.trans hts
    exact ⟨(⟨basisWord F b (t \ v),word_mem_cut F b hds⟩ : cut F b s) ⊗ₜ[k]
      (⟨basisWord F b v,word_mem_cut F b hvs⟩ : cut F b s),rfl⟩
  | zero => simpa only [map_zero] using (LinearMap.range _).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (LinearMap.range _).add_mem hx hy
  | smul c x _ hx => simpa only [map_smul] using (LinearMap.range _).smul_mem c hx

include hF in
/-- Finite coefficient support chooses a finite cut for every element. -/
theorem exists_cut (x : Coordinate k M F) : ∃ s : Finset I, x ∈ cut F b s := by
  classical
  let c := (wordBasis F hF b).repr x
  let s := c.support.biUnion id
  refine ⟨s,?_⟩
  rw [← (wordBasis F hF b).linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro t ht
  rw [wordBasis_apply]
  exact Submodule.smul_mem _ _ (word_mem_cut F b (by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨t,ht,hi⟩))

include hF in
/-- ONE finite tensor-stable cut and ONE uniform mixed-slice length for each element. -/
theorem finite_cut_nilpotent (x : Coordinate k M F) :
    ∃ s : Finset I, x ∈ cut F b s ∧ Module.Finite k (cut F b s) ∧
      (∀ y ∈ cut F b s, FrobeniusEnvelopingGroup.delta k M F y ∈
        LinearMap.range (TensorProduct.map (cut F b s).subtype (cut F b s).subtype)) ∧
      (∀ ps : List (Coordinate k M F →ₗ[k] k), s.card < ps.length →
        (∀ φ ∈ ps, φ 1 = 0) → ∀ y ∈ cut F b s, mixedSlice F ps y = 0) := by
  obtain ⟨s,hs⟩ := exists_cut F b hF x
  exact ⟨s,hs,cut_finite F b s,fun y hy => cut_delta F b s hy,
    fun ps hp hps y hy => mixedSlice_kills F b ps hps s.card hp (cut_le_bounded F b s hy)⟩

end LocalDensityMass.FrobeniusEnvelopingConilpotence
