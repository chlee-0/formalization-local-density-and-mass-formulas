import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeIntegral
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! Integral source balls and cofinal rectangles with normal error in powers
of the maximal ideal. -/

noncomputable section

open Metric Set
open scoped Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension GramTubeSupport
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

local instance choRectPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance choRectCharZero : CharZero K := charZero K
local instance choRectUltra : IsUltrametricDist K := ultrametric K
local instance choRectDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRectResidueFintype : Fintype (Residue K) := residueFintype K
local instance choRectResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

private abbrev rectangleUniformizer : Integers K := (base K).uniformizer

variable {n : ℕ}
local notation "A" => Integers K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => Fin (orthogonalDimension n) → K
local notation "V" => BasedLattice.GramUpperIndex n → K
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K))
local notation "π" => rectangleUniformizer K
local notation "πK" => Subring.subtype (Integers K) (rectangleUniformizer K)

local instance choRectMatrixUltra : IsUltrametricDist M :=
  inferInstanceAs (IsUltrametricDist (Fin n → Fin n → K))

/-- Every radius at most one about an integral matrix gives an integral ball
in the entry norm. -/
theorem choGram_ambient_integral (g : Matrix (Fin n) (Fin n) A) (r : ℝ) (hr : r ≤ 1) :
    closedBall (J g) r ⊆ (gramTubeTargetLattice n A : Set M) := by
  intro X hX
  change X ∈ gramTubeTargetLattice n A
  rw [gramTubeTargetLattice, AddSubgroup.mem_map]
  have hdiff : ‖X - J g‖ ≤ 1 := by
    have h := (mem_closedBall.mp hX).trans hr
    rwa [dist_eq_norm] at h
  let Y : Matrix (Fin n) (Fin n) A := fun i j => by
    refine ⟨X i j, ?_⟩
    have hsub : X i j - (g i j : K) ∈ A :=
      (NormedDyadicField.integer_mem_iff K _).2
        ((Matrix.norm_entry_le_entrywise_sup_norm (X - J g)).trans hdiff)
    have hsum := (Integers K).add_mem hsub (g i j).property
    simpa only [sub_add_cancel] using hsum
  exact ⟨Y, trivial, rfl⟩

private theorem relativeGramErrorBall_norm (r : ℕ) {x : V}
    (hx : x ∈ relativeGramErrorBall K (n := n) r) :
    ‖x‖ ≤ ‖πK‖ ^ r := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := hx
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg πK) r)).2 fun q => ?_
  have hI : IsLocalRing.maximalIdeal A ^ r = Ideal.span {π ^ r} := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hI ▸ hy q)
  change ‖(y q : K)‖ ≤ _
  rw [hz, Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg πK) _)
    ((NormedDyadicField.integer_mem_iff K _).1 z.property)

/-- If the tangent image already fits on the zero-error slice, the
same image works uniformly with all sufficiently deep error balls. -/
theorem choGram_rectangle_inside (D : M ≃L[K] W × V) (r : ℝ) (hr : 0 < r)
    (T : Set W) (hT : ∀ w ∈ T, (w, (0 : V)) ∈ D '' closedBall 0 r) :
    ∃ d : ℕ, ∀ s : ℕ, d ≤ s →
      T ×ˢ relativeGramErrorBall K (n := n) s ⊆ D '' closedBall 0 r := by
  let f : V → M := fun v => D.symm (0, v)
  have hF : Continuous f := D.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hOpen : IsOpen (f ⁻¹' ball (0 : M) r) := isOpen_ball.preimage hF
  have h0 : (0 : V) ∈ f ⁻¹' ball (0 : M) r := by
    change D.symm ((0 : W), (0 : V)) ∈ ball 0 r
    rw [show ((0 : W), (0 : V)) = 0 from rfl, map_zero]
    exact mem_ball_self hr
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  have hp : ‖πK‖ < 1 := uniformizer_norm_lt_one K
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hδ hp
  refine ⟨d, fun s hs x hx => ?_⟩
  have hsmall : x.2 ∈ ball (0 : V) δ := by
    rw [mem_ball, dist_zero_right]
    exact ((relativeGramErrorBall_norm K s hx.2).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hp.le hs)).trans_lt hd
  have hv : D.symm (0, x.2) ∈ closedBall 0 r :=
    ball_subset_closedBall (hsub hsmall)
  have hw : D.symm (x.1, 0) ∈ closedBall 0 r := by
    obtain ⟨y, hy, he⟩ := hT x.1 hx.1
    rwa [← he, D.symm_apply_apply]
  have hsum : D.symm (x.1, 0) + D.symm (0, x.2) ∈ closedBall 0 r := by
    simp only [mem_closedBall, dist_zero_right] at hw hv ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw hv)
  refine ⟨D.symm x, ?_, D.apply_symm_apply x⟩
  rwa [← map_add, show (x.1, (0 : V)) + ((0 : W), x.2) = x by simp] at hsum

/-- A tangent closed ball of positive radius can always be fitted in the
zero-error slice of the given linear image. -/
theorem choGram_tangentBall_inside (D : M ≃L[K] W × V) (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ closedBall (0 : W) ε, (w, (0 : V)) ∈ D '' closedBall 0 r := by
  let f : W → M := fun w => D.symm (w, 0)
  have hF : Continuous f := D.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hOpen : IsOpen (f ⁻¹' ball (0 : M) r) := isOpen_ball.preimage hF
  have h0 : (0 : W) ∈ f ⁻¹' ball (0 : M) r := by
    change D.symm ((0 : W), (0 : V)) ∈ ball 0 r
    rw [show ((0 : W), (0 : V)) = 0 from rfl, map_zero]
    exact mem_ball_self hr
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  refine ⟨ε / 2, by positivity, fun w hw => ⟨D.symm (w, 0), ?_, D.apply_symm_apply _⟩⟩
  exact ball_subset_closedBall (he (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith))))

/-- The finitely many tangent images admit one common error depth. -/
theorem choGram_rectangles_fin {k : ℕ} (D : Fin k → M ≃L[K] W × V)
    (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) (T : Fin k → Set W)
    (hT : ∀ i w, w ∈ T i → (w, (0 : V)) ∈ D i '' closedBall 0 (r i)) :
    ∃ d : ℕ, ∀ s : ℕ, d ≤ s → ∀ i,
      T i ×ˢ relativeGramErrorBall K (n := n) s ⊆ D i '' closedBall 0 (r i) := by
  classical
  choose d hd using fun i => choGram_rectangle_inside K (D i) (r i) (hr i) (T i) (hT i)
  refine ⟨Finset.univ.sup d, fun s hs i => hd i s ?_⟩
  exact (Finset.le_sup (f := d) (Finset.mem_univ i)).trans hs

end LocalDensityMass.Manuscript.Section08
