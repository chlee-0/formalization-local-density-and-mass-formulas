import LocalDensityMass.Invariants.CylinderSampleSections
import LocalDensityMass.Invariants.SmoothStageCongruenceUniformity

/-! Uniform continuity and vanishing congruence-cylinder oscillation. -/

noncomputable section

open scoped BigOperators Topology Uniformity

namespace LocalDensityMass.Manuscript.Section07

/-- For a nested family of reductions, arbitrarily small oscillation
on cylinders is equivalent to uniform continuity in the reduction uniformity. -/
theorem uniformContinuous_reduction_iff {P : Type*} {R : ℕ → Type*}
    (red : ∀ k, P → R k)
    (nested : ∀ j r, j ≤ r → ∀ x y, red r x = red r y → red j x = red j y)
    (test : P → ℝ) :
    @UniformContinuous P ℝ (reductionUniformSpace red) inferInstance test ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ x y, red k x = red k y → |test x - test y| ≤ ε := by
  let : UniformSpace P := reductionUniformSpace red
  let K (k : ℕ) : Set (P × P) := {xy | red k xy.1 = red k xy.2}
  have hd : Directed (· ≥ ·) K := by
    intro j r
    refine ⟨max j r, ?_, ?_⟩
    · intro xy h
      exact nested j (max j r) (le_max_left _ _) xy.1 xy.2 h
    · intro xy h
      exact nested r (max j r) (le_max_right _ _) xy.1 xy.2 h
  have hU : (𝓤 P).HasBasis (fun _ : ℕ => True) K := by
    change (𝓤[reductionUniformSpace red]).HasBasis (fun _ : ℕ => True) K
    simp only [iInf_uniformity, uniformity_comap, bot_uniformity,
      Filter.comap_principal]
    exact Filter.hasBasis_iInf_principal hd
  simpa only [K, Set.mem_ofPred_eq, Real.dist_eq, true_and] using
    (hU.uniformContinuous_iff (Metric.uniformity_basis_dist_le (α := ℝ)) (f := test))

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

include hm in
/-- Uniformly continuous real tests on the Cho first-residue
branch have the same weighted limit for all integral sampling families. -/
theorem density_Cylinder_sampleLimit_of_uniformContinuous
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
    let uX := reductionUniformSpace (fun k : ℕ => fun x : X => (red (k + 1)).comp x.val)
    Nonempty (∀ k, Sample k) ∧ ∀ (test : X → ℝ),
      let value (k : ℕ) (a : Sample k) : ℝ := by
        let : Finite (B →ₐ[A] R (k + 1)) := L.density_Point_finite D (k + 1)
        let : Fintype (P k) := Fintype.ofFinite _
        exact (∑ p, test (a.val p)) / q ^ ((k + 1) * d)
      @UniformContinuous X ℝ uX inferInstance test →
      ∃ l : ℝ, ∀ samples : ∀ k, Sample k,
        Filter.Tendsto (fun k => value k (samples k)) Filter.atTop (𝓝 l) := by
  intro B R s red P X Sample d q uX
  obtain ⟨hSamples, hLimit⟩ := L.density_Cylinder_sampleLimit_of_terminalStage D m hm z
  refine ⟨hSamples, ?_⟩
  intro test value hTest
  let rho (k : ℕ) (x : X) := (red (k + 1)).comp x.val
  have nested (j r : ℕ) (h : j ≤ r) (x y : X) (hxy : rho r x = rho r y) :
      rho j x = rho j y := by
    let t := s (j + 1) (r + 1) (Nat.succ_le_succ h)
    have hred : t.comp (red (r + 1)) = red (j + 1) :=
      AlgHom.ext fun _ => rfl
    change (red (j + 1)).comp x.val = (red (j + 1)).comp y.val
    rw [← hred, AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact congrArg (fun f => t.comp f) hxy
  exact hLimit test ((uniformContinuous_reduction_iff rho nested test).mp hTest)

end LocalDensityMass.BasedLattice
