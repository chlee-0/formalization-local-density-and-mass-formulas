import QuadFormsKB.Analysis.LocalFourierNF

/-! # Coordinate self-dual measure and the trace pairing in a quadratic basis

The measure uses the product of the finite-place self-dual measures.
For the basis `(1, δ)` with `δ² = d`, the trace pairing has diagonal entries `2` and `2 * d`.
-/

open IsDedekindDomain NumberField MeasureTheory Filter Topology Set NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

set_option linter.unusedSectionVars false

namespace QuadFormsKB.Tamagawa.Measure.Weil

noncomputable section

section DiagN

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {ι : Type} [Fintype ι]

local notation "Kv" => v.adicCompletion F

/-- The coordinate self-dual measure $dx_v^{\otimes\iota}$. -/
abbrev volVN : Measure (ι → Kv) := Measure.pi fun _ : ι => Analysis.selfDualV v

end DiagN

section QuadraticTrace

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  {d : k} {b : Module.Basis (Fin 2) k K} (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = algebraMap k K d)

include hb0 in
theorem trace_one_eq_two : Algebra.trace k K 1 = 2 := by
  rw [← map_one (algebraMap k K), Algebra.trace_algebraMap, Module.finrank_eq_card_basis b, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat]

include hb0 hb1 in
theorem trace_delta_eq_zero : Algebra.trace k K (b 1) = 0 := by
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  have h0 : b.repr (b 1 * b 0) 0 = 0 := by
    rw [hb0, mul_one, b.repr_self, Finsupp.single_apply, if_neg (by decide)]
  have h1 : b.repr (b 1 * b 1) 1 = 0 := by
    rw [hb1, Algebra.algebraMap_eq_smul_one, ← hb0, map_smul, b.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, if_neg (by decide), smul_zero]
  rw [h0, h1, add_zero]

include hb0 hb1 in
/-- **The trace Gram matrix of $(1,\delta)$ is $\operatorname{diag}(2, 2d)$**:
$\operatorname{Tr}_{K/k}(xy) = 2x_0y_0 + 2d\,x_1y_1$. -/
theorem traceMatrix_basisOneDelta : Algebra.traceMatrix k b = Matrix.diagonal ![2, 2 * d] := by
  ext i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  fin_cases i <;> fin_cases j
  · simp [hb0, trace_one_eq_two hb0]
  · simp [hb0, trace_delta_eq_zero hb0 hb1]
  · simp [hb0, trace_delta_eq_zero hb0 hb1]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [hb1, Algebra.trace_algebraMap, Module.finrank_eq_card_basis b, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    rfl

include hb0 hb1 in
/-- $\det G = 4d$. -/
theorem discr_basisOneDelta : Algebra.discr k b = 4 * d := by
  rw [Algebra.discr_def, traceMatrix_basisOneDelta hb0 hb1, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

end QuadraticTrace

end

end QuadFormsKB.Tamagawa.Measure.Weil
