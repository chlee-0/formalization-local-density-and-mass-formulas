import LocalDensityMass.Invariants.CylinderSampleBound
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.Linarith

/-! Convergence of the weighted samples on one first-residue branch. -/

noncomputable section

open scoped BigOperators Topology

namespace LocalDensityMass.Manuscript.Section07

/-- Uniform compatibility with coarse samples gives a common real limit. -/
theorem cylinderSamples_tendsto {S : ℕ → Type*}
    (value : ∀ k, S k → ℝ) (reference : ∀ k, S k)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ r, k ≤ r → ∀ a : S r, ∀ b : S k,
      dist (value r a) (value k b) ≤ ε) :
    ∃ l : ℝ, ∀ samples : ∀ k, S k,
      Filter.Tendsto (fun k => value k (samples k)) Filter.atTop (𝓝 l) := by
  have hc : CauchySeq (fun k => value k (reference k)) := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    obtain ⟨k, hk⟩ := h (ε / 2) (half_pos hε)
    exact ⟨k, fun r hr => (hk r hr (reference r) (reference k)).trans_lt (half_lt_self hε)⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, fun samples => Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := h (ε / 2 / 2) (half_pos (half_pos hε))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl (ε / 2) (half_pos hε)
  refine ⟨max k N, fun r hr => ?_⟩
  have hrk := (le_max_left k N).trans hr
  have hsample := hk r hrk (samples r) (reference k)
  have href := hk r hrk (reference r) (reference k)
  have hlimit := hN r ((le_max_right k N).trans hr)
  calc
    _ ≤ dist (value r (samples r)) (value r (reference r)) +
        dist (value r (reference r)) l := dist_triangle _ _ _
    _ ≤ (dist (value r (samples r)) (value k (reference k)) +
        dist (value k (reference k)) (value r (reference r))) +
        dist (value r (reference r)) l := add_le_add (dist_triangle _ _ _) le_rfl
    _ < ε := by
      rw [dist_comm (value k (reference k))]
      linarith

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Arbitrarily small oscillation on coarse cylinders gives convergence of
the weighted real sums to the same limit for all integral sampling choices
on the first-residue branch. The index `k` denotes depth `k + 1`. -/
theorem density_Cylinder_sampleLimit
    (z : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let P (k : ℕ) := {x : B →ₐ[A] R (k + 1) // (s 1 (k + 1) (Nat.succ_pos k)).comp x = z}
    let X := {x : B →ₐ[A] A // (red 1).comp x = z}
    let Sample (k : ℕ) := {a : P k → X // ∀ p, (red (k + 1)).comp (a p).val = p.val}
    let d := n * (n - 1) / 2
    let q := (Nat.card κ : ℝ)
    ∀ (test : X → ℝ),
      let value (k : ℕ) (a : Sample k) : ℝ := by
        let : Finite (B →ₐ[A] R (k + 1)) := L.density_Point_finite D (k + 1)
        let : Fintype (P k) := Fintype.ofFinite _
        exact (∑ p, test (a.val p)) / q ^ ((k + 1) * d)
      ∀ (reference : ∀ k, Sample k),
        (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ x y : X,
          (red (k + 1)).comp x.val = (red (k + 1)).comp y.val → |test x - test y| ≤ ε) →
        ∃ l : ℝ, ∀ samples : ∀ k, Sample k,
          Filter.Tendsto (fun k => value k (samples k)) Filter.atTop (𝓝 l) := by
  intro B R s red P X Sample d q test value reference hOsc
  apply cylinderSamples_tendsto value reference
  intro ε hε
  have hq : 0 < q ^ d := pow_pos (Nat.cast_pos.mpr (Nat.card_pos (α := κ))) d
  obtain ⟨k, hk⟩ := hOsc (ε * q ^ d) (mul_pos hε hq)
  refine ⟨k, fun r hr a b => ?_⟩
  rw [Real.dist_eq]
  calc
    _ ≤ (ε * q ^ d) / q ^ d :=
      L.density_Cylinder_sampleBound D z (k + 1) (r + 1)
        (Nat.succ_pos k) (Nat.succ_le_succ hr) b.val a.val test (ε * q ^ d)
        b.property a.property hk
    _ = ε := mul_div_cancel_right₀ _ hq.ne'

end LocalDensityMass.BasedLattice
