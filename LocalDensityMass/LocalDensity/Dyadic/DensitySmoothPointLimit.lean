import LocalDensityMass.LocalDensity.Dyadic.DensityPointFibers
import LocalDensityMass.Invariants.AffineResidueTubeTopology
import Mathlib.RingTheory.AdicCompletion.RingHom

/-! The integral points as compatible families of finite points. -/

noncomputable section
open IsLocalRing

namespace LocalDensityMass

universe u

variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

namespace DyadicBase

/-- The family indexed by `n` records the reductions at depth `n + 1`. -/
abbrev CongruencePointLimit (B : Type u) [CommRing B] [Algebra A B] :=
  {w : (n : ℕ) → B →ₐ[A] CongruenceRing D.uniformizer (n + 1) //
    ∀ m n (h : m ≤ n), (D.densityQuotientReductionLE
      (m + 1) (n + 1) (Nat.succ_le_succ h)).comp (w n) = w m}

private theorem congruenceIdeal_eq (r : ℕ) :
    Ideal.span ({D.uniformizer ^ r} : Set A) = maximalIdeal A ^ r := by
  rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]

private def congruencePowerEquiv (r : ℕ) :
    CongruenceRing D.uniformizer r ≃ₐ[A] A ⧸ maximalIdeal A ^ r :=
  Ideal.quotientEquivAlgOfEq A (D.congruenceIdeal_eq r)

private theorem congruencePowerEquiv_mk (r : ℕ) :
    (D.congruencePowerEquiv r).toAlgHom.comp
      (Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ r} : Set A))) =
        Ideal.Quotient.mkₐ A (maximalIdeal A ^ r) := by
  apply AlgHom.ext
  intro a
  exact Ideal.quotientEquivAlgOfEq_mk A (D.congruenceIdeal_eq r) a

private def maximalIdealPowerReduction {j r : ℕ} (h : j ≤ r) :
    A ⧸ maximalIdeal A ^ r →ₐ[A] A ⧸ maximalIdeal A ^ j :=
  Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)

private theorem congruencePowerEquiv_reduce {j r : ℕ} (h : j ≤ r) :
    (maximalIdealPowerReduction (A := A) h).comp
      (D.congruencePowerEquiv r).toAlgHom =
        (D.congruencePowerEquiv j).toAlgHom.comp (D.densityQuotientReductionLE j r h) := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hr := AlgHom.congr_fun (D.congruencePowerEquiv_mk r) a
  have hj := AlgHom.congr_fun (D.congruencePowerEquiv_mk j) a
  change maximalIdealPowerReduction (A := A) h
    ((D.congruencePowerEquiv r).toAlgHom (Ideal.Quotient.mk _ a)) =
      (D.congruencePowerEquiv j).toAlgHom (Ideal.Quotient.mk _ a)
  change (D.congruencePowerEquiv r).toAlgHom (Ideal.Quotient.mk _ a) =
    Ideal.Quotient.mk _ a at hr
  rw [hr]
  exact hj.symm

variable [IsAdicComplete (maximalIdeal A) A]
variable {B : Type u} [CommRing B] [Algebra A B]

private def reduceIntegralPoint (x : B →ₐ[A] A) : D.CongruencePointLimit B :=
  ⟨fun n => (Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ (n + 1)} : Set A))).comp x,
    fun _ _ _ => AlgHom.ext fun _ => rfl⟩

/-- The positive-depth congruence tower reconstructs an integral point over
the complete base. Its transitions are the quotient reductions. -/
def integralPointCongruenceLimit : (B →ₐ[A] A) ≃ D.CongruencePointLimit B :=
  Equiv.ofBijective (D.reduceIntegralPoint (B := B)) (by
    constructor
    · intro x y h
      apply IsAdicComplete.algHom_ext (maximalIdeal A)
      intro r
      cases r with
      | zero =>
        let : Subsingleton (A ⧸ maximalIdeal A ^ 0) := by
          rw [pow_zero, Ideal.one_eq_top]
          infer_instance
        exact AlgHom.ext fun _ => Subsingleton.elim _ _
      | succ n =>
        have hn := congrArg (fun w : D.CongruencePointLimit B => w.val n) h
        have he := congrArg ((D.congruencePowerEquiv (n + 1)).toAlgHom.comp) hn
        simpa only [reduceIntegralPoint, ← AlgHom.comp_assoc, congruencePowerEquiv_mk] using he
    · intro w
      let f : (r : ℕ) → B →ₐ[A] A ⧸ maximalIdeal A ^ r
        | 0 => (maximalIdealPowerReduction (A := A) (Nat.zero_le 1)).comp
            ((D.congruencePowerEquiv 1).toAlgHom.comp (w.val 0))
        | n + 1 => (D.congruencePowerEquiv (n + 1)).toAlgHom.comp (w.val n)
      have compat {j r : ℕ} (h : j ≤ r) :
          (maximalIdealPowerReduction (A := A) h).comp (f r) = f j := by
        cases j with
        | zero =>
          let : Subsingleton (A ⧸ maximalIdeal A ^ 0) := by
            rw [pow_zero, Ideal.one_eq_top]
            infer_instance
          exact AlgHom.ext fun _ => Subsingleton.elim _ _
        | succ j =>
          cases r with
          | zero => omega
          | succ r =>
            change (maximalIdealPowerReduction (A := A) h).comp
              ((D.congruencePowerEquiv (r + 1)).toAlgHom.comp (w.val r)) =
                (D.congruencePowerEquiv (j + 1)).toAlgHom.comp (w.val j)
            rw [← AlgHom.comp_assoc, D.congruencePowerEquiv_reduce h, AlgHom.comp_assoc,
              w.property j r (Nat.le_of_succ_le_succ h)]
      refine ⟨IsAdicComplete.liftAlgHom (maximalIdeal A) f (fun h => compat h), ?_⟩
      apply Subtype.ext
      funext n
      apply AlgHom.ext
      intro t
      apply (D.congruencePowerEquiv (n + 1)).injective
      have he := (D.congruencePowerEquiv_mk (n + 1))
      have hx := IsAdicComplete.mkₐ_comp_liftAlgHom (maximalIdeal A) f
        (fun h => compat h) (n + 1)
      change ((D.congruencePowerEquiv (n + 1)).toAlgHom.comp
        (Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ (n + 1)} : Set A))))
        ((IsAdicComplete.liftAlgHom (maximalIdeal A) f (fun h => compat h)) t) =
          (D.congruencePowerEquiv (n + 1)).toAlgHom (w.val n t)
      rw [he]
      exact AlgHom.congr_fun hx t)

/-- Each coordinate of the equivalence is the literal reduction map. -/
theorem integralPointCongruenceLimit_apply (x : B →ₐ[A] A) (n : ℕ) :
    (D.integralPointCongruenceLimit x).val n =
      (Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ (n + 1)} : Set A))).comp x := rfl

section Topology

open Filter Topology Manuscript.Section07

variable [TopologicalSpace A] [IsTopologicalRing A] [Algebra.FiniteType A B]

/-- The affine evaluation topology agrees with the limit topology of the
discrete congruence point sets. -/
def integralPointCongruenceHomeomorph (hA : IsAdic (maximalIdeal A)) :
    letI : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
    letI (n : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
    (B →ₐ[A] A) ≃ₜ D.CongruencePointLimit B := by
  letI : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
  letI (n : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
  letI (n : ℕ) : DiscreteTopology (B →ₐ[A] CongruenceRing D.uniformizer (n + 1)) :=
    discreteTopology_bot _
  let e : (B →ₐ[A] A) ≃ D.CongruencePointLimit B := D.integralPointCongruenceLimit
  have reduction_eq_iff (x y : B →ₐ[A] A) (n : ℕ) : (e x).val n = (e y).val n ↔
      (Ideal.Quotient.mkₐ A (maximalIdeal A ^ (n + 1))).comp x =
        (Ideal.Quotient.mkₐ A (maximalIdeal A ^ (n + 1))).comp y := by
    change (D.integralPointCongruenceLimit x).val n =
      (D.integralPointCongruenceLimit y).val n ↔ _
    rw [D.integralPointCongruenceLimit_apply, D.integralPointCongruenceLimit_apply]
    let q := D.congruencePowerEquiv (n + 1)
    have hx : q.toAlgHom.comp
        (Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ (n + 1)} : Set A))) =
          Ideal.Quotient.mkₐ A (maximalIdeal A ^ (n + 1)) :=
      D.congruencePowerEquiv_mk (n + 1)
    constructor
    · intro h
      simpa only [← AlgHom.comp_assoc, hx] using congrArg (q.toAlgHom.comp) h
    · intro h
      apply AlgHom.ext
      intro t
      apply q.injective
      let red := Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ (n + 1)} : Set A))
      have hh : q.toAlgHom.comp (red.comp x) = q.toAlgHom.comp (red.comp y) := by
        rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hx]
        exact h
      exact AlgHom.congr_fun hh t
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · have hc : Continuous (fun x : B →ₐ[A] A => (e x).val) := by
      apply continuous_pi
      intro n
      rw [continuous_iff_continuousAt]
      intro x
      rw [ContinuousAt, nhds_discrete (B →ₐ[A] CongruenceRing D.uniformizer (n + 1))]
      apply tendsto_pure.2
      exact (affineIntegralPoint_nhdsBasis (maximalIdeal A) hA x).mem_of_superset
        (Nat.succ_pos n) (fun y hy => (reduction_eq_iff y x n).2 hy)
    exact hc.subtype_mk (fun x => (e x).property)
  · rw [continuous_iff_continuousAt]
    intro w
    apply (affineIntegralPoint_nhdsBasis (maximalIdeal A) hA (e.symm w)).tendsto_right_iff.2
    intro r hr
    cases r with
    | zero => omega
    | succ n =>
      have h : ContinuousAt (fun v : D.CongruencePointLimit B => v.val n) w :=
        ((continuous_apply n).comp continuous_subtype_val).continuousAt
      rw [ContinuousAt, nhds_discrete (B →ₐ[A] CongruenceRing D.uniformizer (n + 1))] at h
      exact (tendsto_pure.1 h).mono fun v hv => (reduction_eq_iff (e.symm v) (e.symm w) n).1
        (by simpa only [e.apply_symm_apply] using hv)

end Topology

end DyadicBase

namespace BasedLattice

variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F]
  [IsAdicComplete (maximalIdeal A) A] {n : ℕ} (L : BasedLattice A F n)

/-- The stage points, at every stage and in particular at the
terminal stage, are recovered from their compatible finite reductions. -/
def densityStagePointCongruenceLimit (m : ℕ) :
    let B := (L.geometricDilatationStage D m).carrier
    (B →ₐ[A] A) ≃ D.CongruencePointLimit B :=
  D.integralPointCongruenceLimit

/-- The same point limit identifies the topology of the stage with
the subspace topology from its discrete congruence levels. -/
def densityStagePointCongruenceHomeomorph [TopologicalSpace A] [IsTopologicalRing A]
    (m : ℕ) (hA : IsAdic (maximalIdeal A)) :
    let B := (L.geometricDilatationStage D m).carrier
    letI : TopologicalSpace (B →ₐ[A] A) := Manuscript.Section07.affineIntegralPointTopology
    letI (n : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
    (B →ₐ[A] A) ≃ₜ D.CongruencePointLimit B :=
  D.integralPointCongruenceHomeomorph hA

end BasedLattice

end LocalDensityMass
