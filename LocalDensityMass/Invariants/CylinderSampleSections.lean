import LocalDensityMass.Invariants.CylinderSampleLimit
import LocalDensityMass.Invariants.StageCylinderTransport
import LocalDensityMass.Invariants.SmoothStageFiniteResidueLift

/-! Integral samples and their common weighted limit on the Cho model. -/

noncomputable section

open scoped BigOperators Topology

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

include hm in
/-- Every positive-depth Cho point has an integral lift, obtained
from a lift of its image on the terminal smooth stage. -/
theorem density_Point_lift (r : ℕ) (hr : 0 < r)
    (w : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) :
    ∃ x : L.wholeRhoFibreRing D →ₐ[A] A,
      (Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})).comp x = w := by
  let : Algebra A κ := D.reduction.toAlgebra
  let t := L.densityStagePointEquiv D m hm (CongruenceRing D.uniformizer r) w
  let z := (D.densityFirstResidueAlgEquiv.toAlgHom.comp
    (D.densityQuotientReductionLE 1 r hr)).comp t
  obtain ⟨y, _, hy⟩ := L.density_smoothStageFiniteResidueLift D m hm z r hr t rfl
  let e := L.densityStagePointEquiv D m hm A
  let x := e.symm y
  refine ⟨x, ?_⟩
  apply (L.densityStagePointEquiv D m hm (CongruenceRing D.uniformizer r)).injective
  rw [L.density_StagePointEquiv_comp D m hm]
  change (Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})).comp (e (e.symm y)) = t
  rw [e.apply_symm_apply]
  exact hy

include hm in
/-- The Cho branch supplies its integral sampling families.
Every such family has the same weighted limit when coarse-cylinder
oscillation can be made arbitrarily small. -/
theorem density_Cylinder_sampleLimit_of_terminalStage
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
    Nonempty (∀ k, Sample k) ∧ ∀ (test : X → ℝ),
      let value (k : ℕ) (a : Sample k) : ℝ := by
        let : Finite (B →ₐ[A] R (k + 1)) := L.density_Point_finite D (k + 1)
        let : Fintype (P k) := Fintype.ofFinite _
        exact (∑ p, test (a.val p)) / q ^ ((k + 1) * d)
      (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ x y : X,
        (red (k + 1)).comp x.val = (red (k + 1)).comp y.val → |test x - test y| ≤ ε) →
      ∃ l : ℝ, ∀ samples : ∀ k, Sample k,
        Filter.Tendsto (fun k => value k (samples k)) Filter.atTop (𝓝 l) := by
  intro B R s red P X Sample d q
  have lift (k : ℕ) (p : P k) : ∃ x : X, (red (k + 1)).comp x.val = p.val := by
    obtain ⟨x, hx⟩ := L.density_Point_lift D m hm (k + 1) (Nat.succ_pos k) p.val
    have hred : (s 1 (k + 1) (Nat.succ_pos k)).comp (red (k + 1)) = red 1 :=
      AlgHom.ext fun _ => rfl
    refine ⟨⟨x, ?_⟩, hx⟩
    rw [← hred, AlgHom.comp_assoc, hx]
    exact p.property
  let reference (k : ℕ) : Sample k :=
    ⟨fun p => (lift k p).choose, fun p => (lift k p).choose_spec⟩
  exact ⟨⟨reference⟩, fun test => L.density_Cylinder_sampleLimit D z test reference⟩

end LocalDensityMass.BasedLattice
