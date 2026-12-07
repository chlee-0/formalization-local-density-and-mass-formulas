import LocalDensityMass.LocalDensity.Odd.GramTransverseJacobian

/-! The strict differential of multiplication in the sorted Gram-tube chart. -/

noncomputable section

open scoped Matrix.Norms.Elementwise BigOperators

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.GramMapDifferential
open Filter Topology

variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "V" => Upper n → K

/-- The derivative of the product in a group chart with an arbitrary
transverse parametrization, including the local inverse of the Gram error. -/
def gramTubeProductDerivative (g U : M) (D : E →L[K] M) (B : V →L[K] M) :
    E × V →L[K] M where
  toFun v := D v.1 * U + g * B v.2
  map_add' := by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, mul_add]
    abel
  map_smul' := by
    intro a v
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, RingHom.id_apply]
  cont :=
    ((D.continuous.comp continuous_fst).matrix_mul continuous_const).add
      (continuous_const.matrix_mul (B.continuous.comp continuous_snd))

@[simp] theorem gramTubeProductDerivative_apply (g U : M)
    (D : E →L[K] M) (B : V →L[K] M) (v : E × V) :
    gramTubeProductDerivative g U D B v = D v.1 * U + g * B v.2 := rfl

/-- The chart product uses the full matrix multiplication derivative. -/
theorem hasStrictFDerivAt_gramTubeProduct
    (φ : E → M) (ψ : V → V) (D : E →L[K] M) (T : V →L[K] V)
    (π : K) (s : Fin n → ℕ) (j : ℕ) (x : E) (y : V)
    (hφ : HasStrictFDerivAt φ D x) (hψ : HasStrictFDerivAt ψ T y) :
    HasStrictFDerivAt
      (fun p : E × V => φ p.1 * (1 + scaledUpper π s j (ψ p.2)))
      (gramTubeProductDerivative (φ x) (1 + scaledUpper π s j (ψ y))
        D ((upperEmbedding (fun i => π ^ (j - s i))).comp T)) (x, y) := by
  let B : V →L[K] M := upperEmbedding (fun i => π ^ (j - s i))
  have hB (z : V) : B z = scaledUpper π s j z := by
    ext a b
    exact upperEmbedding_apply _ _ _ _
  let U (z : V) : M := 1 + scaledUpper π s j (ψ z)
  have hU := (B.hasStrictFDerivAt.comp y hψ).add_const (1 : M)
  have hUeq : (fun z : V => B (ψ z) + 1) = U := by
    funext z
    simp only [U, hB, add_comm]
  rw [hUeq] at hU
  let ev (a b : Fin n) : M →L[K] K :=
    (ContinuousLinearMap.proj b : (Fin n → K) →L[K] K).comp
      (ContinuousLinearMap.proj a : (Fin n → Fin n → K) →L[K] (Fin n → K))
  have hl (a b : Fin n) := (ev a b).hasStrictFDerivAt.comp (x, y) (hφ.comp (x, y) hasStrictFDerivAt_fst)
  have hr (a b : Fin n) := (ev a b).hasStrictFDerivAt.comp (x, y) (hU.comp (x, y) hasStrictFDerivAt_snd)
  apply hasStrictFDerivAt_pi''
  intro a
  apply hasStrictFDerivAt_pi''
  intro b
  have h := HasStrictFDerivAt.sum (u := Finset.univ) (fun t _ => (hl a t).mul (hr t b))
  convert h using 1
  · funext p
    simp only [Finset.sum_apply]
    change (φ p.1 * U p.2) a b = ∑ t, φ p.1 a t * U p.2 t b
    rw [Matrix.mul_apply]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply, add_apply, smul_apply, Finset.sum_apply]
    change (D v.1 * U y + φ x * B (T v.2)) a b =
      ∑ t, (φ x a t * B (T v.2) t b + U y t b * D v.1 a t)
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring

/-- For isometry directions the ambient Gram error sees only the transverse
factor, with its normalization before the change of variables. -/
theorem gramTubeProduct_gramError_entry
    (π : K) (s : Fin n → ℕ) (u : Fin n → Kˣ) (j : ℕ)
    (hs : ∀ a, s a ≤ j) (g : M) (z : V) (p : Upper n) :
    let G := Matrix.diagonal (fun a => π ^ s a * (u a : K))
    let U := 1 + scaledUpper π s j z
    g.transpose * G * g = G →
      ((g * U).transpose * G * (g * U) - G) p.val.1 p.val.2 =
        π ^ j * normalizedCoordinates π s u j z p := by
  intro G U hg
  have h : (g * U).transpose * G * (g * U) = U.transpose * G * U := by
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using
      congrArg (fun X : M => U.transpose * X * U) hg
  rw [h]
  exact gram_error_entry π s u j hs z p

end LocalDensity.Odd.GramTransverseCoordinates
