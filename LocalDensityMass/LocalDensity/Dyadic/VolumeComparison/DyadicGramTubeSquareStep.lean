import LocalDensityMass.LocalDensity.Basic.NonarchimedeanClosedBall
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! The integral square-root branch and its analytic inverse over the field. -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open scoped Topology Matrix.Norms.Elementwise NNReal

namespace LocalDensityMass.Manuscript.Section08

section SquareStep

variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) F

private theorem matrixNormMul (hna : IsNonarchimedean (norm : F → ℝ)) (X Y : M) :
    ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  refine (Matrix.norm_le_iff (mul_nonneg (norm_nonneg X) (norm_nonneg Y))).2 fun i j => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun z : F => ‖z‖ ≤ ‖X‖ * ‖Y‖)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using mul_nonneg (norm_nonneg X) (norm_nonneg Y)) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
    (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _) (norm_nonneg _)

private theorem matrixNormAdd (hna : IsNonarchimedean (norm : F → ℝ)) (X Y : M) :
    ‖X + Y‖ ≤ max ‖X‖ ‖Y‖ := by
  refine (Matrix.norm_le_iff (le_max_of_le_left (norm_nonneg X))).2 fun i j => ?_
  rw [Matrix.add_apply]
  exact (hna _ _).trans (max_le_max (Matrix.norm_entry_le_entrywise_sup_norm X)
    (Matrix.norm_entry_le_entrywise_sup_norm Y))

def GramTubeSupport.squareStep (p : F) (U : M) : M := U + p • (U * U)

open GramTubeSupport

private theorem squareStep_perturbation (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) :
    LipschitzOnWith ‖p‖₊ (fun U : M => squareStep p U - U) (closedBall 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro U hU V hV
  have hU' : ‖U‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hU
  have hV' : ‖V‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hV
  have hsquare : U * U - V * V = U * (U - V) + (U - V) * V := by noncomm_ring
  have hnorm : ‖U * U - V * V‖ ≤ ‖U - V‖ := by
    rw [hsquare]
    apply (matrixNormAdd hna _ _).trans
    apply max_le
    · exact (matrixNormMul hna _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hU')
    · exact (matrixNormMul hna _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hV')
  rw [dist_eq_norm, dist_eq_norm]
  simp only [squareStep, add_sub_cancel_left, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg p)

private theorem squareStep_bijOn [CompleteSpace F]
    (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) (hp : ‖p‖ < 1) :
    BijOn (squareStep p : M → M) (closedBall 0 1) (closedBall 0 1) := by
  let : IsUltrametricDist M := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (matrixNormAdd hna)
  let : CompleteSpace M := inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have h := LocalDensity.bijOn_closedBall_of_lipschitzOnWith_sub_id
    (f := squareStep p) (x := (0 : M)) (r := 1) (show ‖p‖₊ < 1 from hp)
    (squareStep_perturbation hna p) zero_le_one Subset.rfl
  simpa [squareStep] using h

private theorem squareStep_preserves_adjoint_equation (hna : IsNonarchimedean (norm : F → ℝ)) (p : F)
    (hp : ‖p‖ < 1) (S U : M) (hU : ‖U‖ ≤ 1)
    (h : (squareStep p U).transpose * S = S * squareStep p U) :
    U.transpose * S = S * U := by
  let D := U.transpose * S - S * U
  have hzero : D + p • (U.transpose * D + D * U) = 0 := by
    calc
      D + p • (U.transpose * D + D * U) =
          (squareStep p U).transpose * S - S * squareStep p U := by
        simp only [D, squareStep, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_mul, add_mul, mul_add, mul_sub, sub_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_add, smul_sub]
        simp only [mul_assoc]
        abel
      _ = 0 := sub_eq_zero.mpr h
  have hnorm : ‖U.transpose * D + D * U‖ ≤ ‖D‖ := by
    apply (matrixNormAdd hna _ _).trans
    apply max_le
    · refine (matrixNormMul hna _ _).trans ?_
      rw [Matrix.norm_transpose]
      exact mul_le_of_le_one_left (norm_nonneg _) hU
    · exact (matrixNormMul hna _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hU)
  have hd : D = -(p • (U.transpose * D + D * U)) := eq_neg_of_add_eq_zero_left hzero
  have hdle : ‖D‖ ≤ ‖p‖ * ‖D‖ := by
    calc
      ‖D‖ = ‖p‖ * ‖U.transpose * D + D * U‖ := by
        conv_lhs => rw [hd, norm_neg, norm_smul]
      _ ≤ ‖p‖ * ‖D‖ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  have hd0 : D = 0 := by
    by_contra hne
    have hlt : ‖p‖ * ‖D‖ < 1 * ‖D‖ := mul_lt_mul_of_pos_right hp (norm_pos_iff.mpr hne)
    exact (not_lt_of_ge hdle) (by simpa only [one_mul] using hlt)
  exact sub_eq_zero.mp hd0

/-- The unique small root of the normalized matrix square equation on the unit ball. -/
def squareStepRoot [CompleteSpace F] (hna : IsNonarchimedean (norm : F → ℝ))
    (p : F) (hp : ‖p‖ < 1) (W : M) : M := by
  classical
  exact if hW : W ∈ closedBall (0 : M) 1 then
    Classical.choose ((squareStep_bijOn hna p hp).2.2 hW) else 0

/-- The selected root is integral and solves the normalized square equation. -/
theorem squareStepRoot_spec [CompleteSpace F] (hna : IsNonarchimedean (norm : F → ℝ))
    (p : F) (hp : ‖p‖ < 1) {W : M} (hW : W ∈ closedBall (0 : M) 1) :
    squareStepRoot hna p hp W ∈ closedBall (0 : M) 1 ∧
      squareStep p (squareStepRoot hna p hp W) = W := by
  classical
  unfold squareStepRoot
  rw [dite_eq_left hW]
  exact Classical.choose_spec ((squareStep_bijOn hna p hp).2.2 hW)

theorem GramTubeSupport.squareStepRoot_mem [CompleteSpace F]
    (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) (hp : ‖p‖ < 1) (W : M) :
    squareStepRoot hna p hp W ∈ closedBall (0 : M) 1 := by
  by_cases hW : W ∈ closedBall (0 : M) 1
  · exact (squareStepRoot_spec hna p hp hW).1
  · rw [squareStepRoot, dite_eq_right hW]
    exact mem_closedBall_self zero_le_one

theorem GramTubeSupport.squareStepRoot_gram [CompleteSpace F]
    (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) (hp : ‖p‖ < 1)
    (S W : M) (hW : W ∈ closedBall (0 : M) 1) (hAdj : W.transpose * S = S * W) :
    let R := (1 : M) + ((2 : F) * p) • squareStepRoot hna p hp W
    R.transpose * S * R = S + ((4 : F) * p) • (S * W) := by
  let U := squareStepRoot hna p hp W
  let R := (1 : M) + ((2 : F) * p) • U
  change R.transpose * S * R = S + ((4 : F) * p) • (S * W)
  have ⟨hU, hEval⟩ := squareStepRoot_spec hna p hp hW
  have hUAdj : U.transpose * S = S * U := by
    apply squareStep_preserves_adjoint_equation hna p hp S U
    · simpa [U, mem_closedBall, dist_eq_norm] using hU
    · change (squareStep p (squareStepRoot hna p hp W)).transpose * S =
        S * squareStep p (squareStepRoot hna p hp W)
      simpa only [hEval] using hAdj
  have hRAdj : R.transpose * S = S * R := by
    simp [R, Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add, hUAdj]
  have hR2 : R * R = 1 + ((4 : F) * p) • squareStep p U := by
    simp only [R, squareStep, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    module
  calc
    R.transpose * S * R = S * (R * R) := by rw [hRAdj, mul_assoc]
    _ = S + ((4 : F) * p) • (S * W) := by
      rw [hR2, show squareStep p U = W from hEval, mul_add, mul_one, Matrix.mul_smul]

private theorem matrixMul_bounded (hna : IsNonarchimedean (norm : F → ℝ)) :
    IsBoundedBilinearMap F (fun v : M × M => v.1 * v.2) where
  add_left := add_mul
  smul_left := Matrix.smul_mul
  add_right := mul_add
  smul_right := fun c X Y => Matrix.mul_smul X c Y
  bound := ⟨1, zero_lt_one, fun X Y => by simpa only [one_mul] using matrixNormMul hna X Y⟩

theorem GramTubeSupport.analyticAt_matrixProduct (hna : IsNonarchimedean (norm : F → ℝ))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace F V]
    {f g : V → M} {x : V} (hf : AnalyticAt F f x) (hg : AnalyticAt F g x) :
    AnalyticAt F (fun z => f z * g z) x := by
  have hmul : AnalyticAt F (fun z : M × M => z.1 * z.2) (f x, g x) :=
    ((matrixMul_bounded hna).toContinuousLinearMap).analyticAt_bilinear (f x, g x)
  exact AnalyticAt.comp₂ (f := f) (g := g) (x := x) hmul hf hg

private theorem squareStep_analyticAt (hna : IsNonarchimedean (norm : F → ℝ))
    (p : F) (U : M) : AnalyticAt F (squareStep p) U :=
  analyticAt_id.add ((analyticAt_matrixProduct hna analyticAt_id analyticAt_id).const_smul (c := p))

set_option maxHeartbeats 800000 in
private theorem squareStep_strictEquivAt [CompleteSpace F]
    (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) (hp : ‖p‖ < 1)
    (U : M) (hUnorm : ‖U‖ ≤ 1) :
    ∃ d : M ≃L[F] M, HasStrictFDerivAt (squareStep p) d.toContinuousLinearMap U := by
  let : CompleteSpace M := inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  let B := matrixMul_bounded (n := n) hna
  let I := ContinuousLinearMap.id F M
  let DSq := (B.deriv (U, U)).comp (I.prod I)
  have hid : HasStrictFDerivAt (fun H : M => H) I U := I.hasStrictFDerivAt
  have hPair : HasStrictFDerivAt (fun H : M => (H, H)) (I.prod I) U := hid.prodMk hid
  have hSq : HasStrictFDerivAt (fun H : M => H * H) DSq U :=
    HasStrictFDerivAt.comp (f := fun H : M => (H, H)) (g := fun z : M × M => z.1 * z.2)
      U (B.hasStrictFDerivAt (U, U)) hPair
  have hFor : HasStrictFDerivAt (squareStep p) _ U := hid.add (hSq.const_smul p)
  let D := fderiv F (squareStep p) U
  have hDmap : D = _ := hFor.hasFDerivAt.fderiv
  have hD (H : M) : D H = H + p • (U * H + H * U) := by
    rw [hDmap]
    change H + p • B.deriv (U, U) (H, H) = _
    rw [IsBoundedBilinearMap.deriv_apply]
  have hker : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro H hH
    change D H = 0 at hH
    rw [hD] at hH
    have heq : H = -(p • (U * H + H * U)) := eq_neg_of_add_eq_zero_left hH
    have hsmall : ‖U * H + H * U‖ ≤ ‖H‖ :=
      (matrixNormAdd hna _ _).trans (max_le
        ((matrixNormMul hna _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUnorm))
        ((matrixNormMul hna _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hUnorm)))
    have hle : ‖H‖ ≤ ‖p‖ * ‖H‖ := by
      calc
        ‖H‖ = ‖p‖ * ‖U * H + H * U‖ := by
          conv_lhs => rw [heq, norm_neg, norm_smul]
        _ ≤ ‖p‖ * ‖H‖ := mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)
    by_contra hne
    exact (not_lt_of_ge hle)
      (by simpa using mul_lt_mul_of_pos_right hp (norm_pos_iff.mpr hne))
  have hInj : Function.Injective D.toLinearMap := LinearMap.ker_eq_bot.mp hker
  have hrange : D.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hInj)
  let d : M ≃L[F] M := ContinuousLinearEquiv.ofBijective D hker hrange
  have hd : d.toContinuousLinearMap = D := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hf : HasStrictFDerivAt (squareStep p) d.toContinuousLinearMap U := by
    rw [hd, hDmap]
    exact hFor
  exact ⟨d, hf⟩

set_option maxHeartbeats 800000 in
/-- The branch selected on the integral unit ball is analytic at every point of that
ball. Its local analytic inverse agrees with the integral root by uniqueness. -/
theorem squareStepRoot_analyticAt [CompleteSpace F]
    (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) (hp : ‖p‖ < 1)
    {W : M} (hW : W ∈ closedBall 0 1) :
    AnalyticAt F (squareStepRoot hna p hp) W := by
  let : IsUltrametricDist M :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (matrixNormAdd hna)
  let : CompleteSpace M := inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  let U := squareStepRoot hna p hp W
  obtain ⟨hU, hUW⟩ := squareStepRoot_spec hna p hp hW
  have hUnorm : ‖U‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hU
  obtain ⟨d, hf⟩ := squareStep_strictEquivAt hna p hp U hUnorm
  let e := hf.toOpenPartialHomeomorph (squareStep p)
  have he : (e : M → M) = squareStep p := hf.toOpenPartialHomeomorph_coe
  have hsource : U ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hval : e U = W := by rw [he]; exact hUW
  have htarget : W ∈ e.target := hval ▸ e.map_source hsource
  have hback : e.symm W = U := by rw [← hval, e.left_inv hsource]
  have ha : AnalyticAt F e U := he.symm ▸ squareStep_analyticAt hna p U
  have hderiv : fderiv F e U = d.toContinuousLinearMap := by
    rw [he]
    exact hf.hasFDerivAt.fderiv
  have hinv := e.analyticAt_symm' hsource ha hderiv
  rw [hval] at hinv
  apply hinv.congr
  have hopen : IsOpen (closedBall (0 : M) 1) :=
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hnear : ∀ᶠ Y in 𝓝 W, e.symm Y ∈ closedBall (0 : M) 1 :=
    (e.continuousAt_symm htarget).eventually_mem
      (hopen.mem_nhds (hback.symm ▸ hU))
  filter_upwards [hopen.mem_nhds hW, hnear, e.open_target.mem_nhds htarget] with Y hY hg ht
  have hEq : squareStep p (e.symm Y) = Y := by rw [← he, e.right_inv ht]
  obtain ⟨hRoot, hEval⟩ := squareStepRoot_spec hna p hp hY
  exact (squareStep_bijOn hna p hp).2.1 hg hRoot (hEq.trans hEval.symm)

/-- The normalized right-hand side for the dyadic square equation. -/
def gramTubeNormalizedError (p : F) (S : M) : M →L[F] M where
  toFun Y := ((4 : F) * p)⁻¹ • (S⁻¹ * Y)
  map_add' := by intros; simp only [mul_add, smul_add]
  map_smul' := by
    intro c Y
    change ((4 : F) * p)⁻¹ • (S⁻¹ * (c • Y)) = c • (((4 : F) * p)⁻¹ • (S⁻¹ * Y))
    rw [Matrix.mul_smul, smul_comm]
  cont := (continuous_const : Continuous (fun _ : M => ((4 : F) * p)⁻¹)).smul
    (continuous_const.matrix_mul continuous_id)

/-- The square-root branch applied to the Gram displacement. -/
def gramTubeCorrection [CompleteSpace F] (hna : IsNonarchimedean (norm : F → ℝ))
    (p : F) (hp : ‖p‖ < 1) (S Y : M) : M :=
  1 + ((2 : F) * p) • squareStepRoot hna p hp (gramTubeNormalizedError p S Y)

/-- Analyticity of the Gram correction at every admissible displacement. -/
theorem gramTubeCorrection_analyticAt [CompleteSpace F]
    (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) (hp : ‖p‖ < 1) (S Y : M)
    (hY : gramTubeNormalizedError p S Y ∈ closedBall 0 1) :
    AnalyticAt F (gramTubeCorrection hna p hp S) Y :=
  analyticAt_const.add (((squareStepRoot_analyticAt hna p hp hY).comp
    ((gramTubeNormalizedError p S).analyticAt Y)).const_smul (c := ((2 : F) * p)))

theorem GramTubeSupport.gramTubeCorrection_continuous [CompleteSpace F]
    (hna : IsNonarchimedean (norm : F → ℝ)) (p : F) (hp : ‖p‖ < 1) (S : M) :
    Continuous (gramTubeCorrection hna p hp S) := by
  have hRoot : Continuous (squareStepRoot hna p hp : M → M) := by
    apply continuous_iff_continuousAt.mpr
    intro W
    by_cases hW : W ∈ closedBall (0 : M) 1
    · exact (squareStepRoot_analyticAt hna p hp hW).continuousAt
    · have hConst : ContinuousAt (fun _ : M => (0 : M)) W := continuousAt_const
      apply hConst.congr
      have hOut : IsOpen (closedBall (0 : M) 1)ᶜ := isClosed_closedBall.isOpen_compl
      filter_upwards [hOut.mem_nhds hW] with Z hZ
      have hNot : Z ∉ closedBall (0 : M) 1 := hZ
      simp only [squareStepRoot, dite_eq_right hNot]
  have hScale : Continuous (fun _ : M => (2 : F) * p) := continuous_const
  have hEval := hRoot.comp (gramTubeNormalizedError p S).continuous
  exact (continuous_const : Continuous (fun _ : M => (1 : M))).add (hScale.smul hEval)

end SquareStep

end LocalDensityMass.Manuscript.Section08
