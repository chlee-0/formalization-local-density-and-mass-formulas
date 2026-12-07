import LocalDensityMass.LocalDensity.Odd.GramTransverseIntegralProduct
import LocalDensityMass.Invariants.GramFibreTranslation

/-! Left translation of the odd Gram-tube chart in the same matrix-entry coordinates. -/

noncomputable section

open Filter Topology
open scoped Matrix.Norms.Elementwise BigOperators

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K
local notation "S" => Lower n ⊕ Upper n

private def entryIndex (n : ℕ) : (Lower n ⊕ Upper n) ≃ Fin n × Fin n where
  toFun
    | .inl p => p.val
    | .inr p => p.val
  invFun p := if h : p.2 < p.1 then .inl ⟨p, h⟩ else .inr ⟨p, le_of_not_gt h⟩
  left_inv p := by
    cases p with
    | inl p => simp only [dite_eq_left p.property]
    | inr p => simp only [dite_eq_right (not_lt_of_ge p.property)]
  right_inv p := by
    by_cases h : p.2 < p.1
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]

private def productCoordinate (q : S) : L × V :=
  match q with
  | .inl q => (Pi.single q 1, 0)
  | .inr q => (0, Pi.single q 1)

/-- Read the derivative on the same lower and upper coordinate columns
and on the same matrix entries as at the identity. -/
def gramTubeMatrixOfDerivative (D : L × V →L[K] M) : Matrix S S K :=
  fun p q => D (productCoordinate q) (entryIndex n p).1 (entryIndex n p).2

set_option maxHeartbeats 800000 in
theorem gramTubeMatrixOfDerivative_productAtIdentity
    (U : M) (D : L →L[K] M) (c : Fin n → K) (T : V →L[K] V) :
    gramTubeMatrixOfDerivative (n := n)
        (gramTubeProductDerivative (1 : M) U D ((upperEmbedding c).comp T)) =
      gramTubeProductDerivativeMatrix U D c T := by
  ext p q
  cases p <;> cases q <;> rfl

/-- The ambient left action is continuous linear for the entrywise topology. -/
def gramTubeLeftMul (g : M) : M →L[K] M where
  toLinearMap := mulLeftLinearMap (Fin n) K g
  cont := continuous_const.matrix_mul continuous_id

@[simp] theorem gramTubeLeftMul_apply (g X : M) : gramTubeLeftMul g X = g * X := rfl

/-- The strict derivative of a translated chart is the left translate
of the strict derivative of the chart. -/
theorem hasStrictFDerivAt_gramTubeLeftTranslate
    (g : M) (f : L × V → M) (D : L × V →L[K] M) (x : L × V)
    (h : HasStrictFDerivAt f D x) :
    HasStrictFDerivAt (fun p => g * f p) ((gramTubeLeftMul g).comp D) x :=
  (gramTubeLeftMul g).hasStrictFDerivAt.comp x h

/-- In the entry order, the signed determinant of the translated
derivative acquires one copy of the isometry determinant per column. -/
theorem gramTubeMatrixOfDerivative_left_det (g : M) (D : L × V →L[K] M) :
    (gramTubeMatrixOfDerivative ((gramTubeLeftMul g).comp D)).det =
      g.det ^ n * (gramTubeMatrixOfDerivative D).det := by
  let b₀ := Matrix.stdBasis K (Fin n) (Fin n)
  let b := b₀.reindex (entryIndex n).symm
  have hb (F : L × V →L[K] M) :
      b.det (fun q => F (productCoordinate q)) = (gramTubeMatrixOfDerivative F).det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [← hb, ← hb]
  change b.det (fun q => mulLeftLinearMap (Fin n) K g (D (productCoordinate q))) = _
  exact (Module.Basis.det_comp b (mulLeftLinearMap (Fin n) K g)
    (fun q => D (productCoordinate q))).trans
    (congrArg (fun a => a * b.det (fun q => D (productCoordinate q)))
      (LocalDensityMass.BasedLattice.gramFibreLeftMatrix_det g))

/-- A Gram isometry preserves the determinant modulus of the chart, including
on the component with determinant minus one. -/
theorem gramTubeMatrixOfDerivative_left_norm_det (G g : M)
    (hG : G.det ≠ 0) (hg : g.transpose * G * g = G) (D : L × V →L[K] M) :
    ‖(gramTubeMatrixOfDerivative ((gramTubeLeftMul g).comp D)).det‖ =
      ‖(gramTubeMatrixOfDerivative D).det‖ := by
  have h := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm] at h
  have hsq : g.det * g.det = 1 := mul_right_cancel₀ hG (h.trans (one_mul _).symm)
  have hn := congrArg (fun a : K => ‖a‖) hsq
  rw [norm_mul, norm_one] at hn
  have hg' : ‖g.det‖ = 1 := by nlinarith [norm_nonneg g.det]
  rw [gramTubeMatrixOfDerivative_left_det, norm_mul, norm_pow, hg', one_pow, one_mul]

/-- The translated analytic product retains its determinant modulus and
its integral derivative on each integral isometry chart. -/
theorem integralGramTube_productAtIsometry_with_lattice [CompleteSpace K]
    (A : Subring K) (hA : IsOpen (A : Set K)) (I : Ideal A) [IsAdicComplete I A]
    (π : A) (hπK : (π : K) ≠ 0) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (u : Fin n → Aˣ) (hu : ∀ a, ‖((u a : A) : K)‖ = 1)
    (j : ℕ) (hs : ∀ a, s a < j) (z : Upper n → A) (hz : ∀ p, ‖(z p : K)‖ ≤ 1)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    ∃ (φ : L → M) (ψ : V → V) (D : L × V →L[K] M),
      φ 0 = g ∧ ψ (incl (E z)) = incl z ∧
      (∀ᶠ x in nhds (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      (∀ᶠ y in nhds (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
      HasStrictFDerivAt (fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2)))
        D (0, incl (E z)) ∧
      ‖(gramTubeMatrixOfDerivative D).det‖ =
        ‖(π : K)‖ ^ (∑ p : Upper n, (j - s p.val.1)) ∧
      (Monotone s → (∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1) →
        ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) →
        ∀ a b, D v a b ∈ A) := by
  dsimp only
  obtain ⟨φ, ψ, D, T, hφ, hψ, hgroup, hinverse, hderiv, hnorm, hlattice⟩ :=
    integralGramTube_productAtIdentity_with_lattice
      A hA I π hπK hπ hna hπnorm hTwo hTwoNorm s u hu j hs z hz
  let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
  have hG : G.det ≠ 0 := by
    dsimp only [G]
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    exact mul_ne_zero (pow_ne_zero _ hπK) (Units.map A.subtype.toMonoidHom (u a)).ne_zero
  let translated (x : L) : M := g * φ x
  let U : M := 1 + scaledUpper (π : K) s j (fun q => (z q : K))
  let c : Fin n → K := fun a => (π : K) ^ (j - s a)
  let D' : L × V →L[K] M :=
    (gramTubeLeftMul g).comp (gramTubeProductDerivative (1 : M) U D ((upperEmbedding c).comp T))
  refine ⟨translated, ψ, D', ?_, hψ, ?_, hinverse, ?_, ?_, ?_⟩
  · change g * φ 0 = g
    rw [hφ, mul_one]
  · filter_upwards [hgroup] with x hx
    refine ⟨?_, fun a b => ?_⟩
    · calc
        (g * φ x).transpose * G * (g * φ x) =
          (φ x).transpose * (g.transpose * G * g) * φ x := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = G := by rw [hg, hx.1]
    · change (g * φ x) a b ∈ A
      rw [Matrix.mul_apply]
      exact A.sum_mem fun k _ => A.mul_mem (hgA a k) (hx.2 k b)
  · simpa only [translated, D', mul_assoc] using hasStrictFDerivAt_gramTubeLeftTranslate g _ _ _ hderiv
  · dsimp only [D']
    rw [gramTubeMatrixOfDerivative_left_norm_det G g hG hg,
      gramTubeMatrixOfDerivative_productAtIdentity]
    exact hnorm
  · intro hsorted hball v hvL hvV a b
    change (g * gramTubeProductDerivative 1 U D ((upperEmbedding c).comp T) v) a b ∈ A
    rw [Matrix.mul_apply]
    exact A.sum_mem fun k _ => A.mul_mem (hgA a k) (hlattice hsorted hball v hvL hvV k b)

/-- At an integral isometry the translated analytic product has the
same determinant modulus at every integral transverse displacement. -/
theorem integralGramTube_productAtIsometry [CompleteSpace K]
    (A : Subring K) (hA : IsOpen (A : Set K)) (I : Ideal A) [IsAdicComplete I A]
    (π : A) (hπK : (π : K) ≠ 0) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (u : Fin n → Aˣ) (hu : ∀ a, ‖((u a : A) : K)‖ = 1)
    (j : ℕ) (hs : ∀ a, s a < j) (z : Upper n → A) (hz : ∀ p, ‖(z p : K)‖ ≤ 1)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    ∃ (φ : L → M) (ψ : V → V) (D : L × V →L[K] M),
      φ 0 = g ∧ ψ (incl (E z)) = incl z ∧
      (∀ᶠ x in nhds (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      (∀ᶠ y in nhds (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
      HasStrictFDerivAt (fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2)))
        D (0, incl (E z)) ∧
      ‖(gramTubeMatrixOfDerivative D).det‖ =
        ‖(π : K)‖ ^ (∑ p : Upper n, (j - s p.val.1)) := by
  dsimp only
  obtain ⟨φ, ψ, D, hφ, hψ, hgroup, hinverse, hderiv, hnorm, _⟩ :=
    integralGramTube_productAtIsometry_with_lattice
      A hA I π hπK hπ hna hπnorm hTwo hTwoNorm s u hu j hs z hz g hgA hg
  exact ⟨φ, ψ, D, hφ, hψ, hgroup, hinverse, hderiv, hnorm⟩

/-- The matrix from the product coordinates represents the same
continuous derivative. Its nonzero determinant supplies the linear inverse. -/
def gramTubeDerivativeContinuousEquiv [CompleteSpace K] (D : L × V →L[K] M)
    (h : (gramTubeMatrixOfDerivative D).det ≠ 0) : (L × V) ≃L[K] M := by
  let b := (Pi.basisFun K (Lower n)).prod (Pi.basisFun K (Upper n))
  let c := (Matrix.stdBasis K (Fin n) (Fin n)).reindex (entryIndex n).symm
  have hcolumn (q : S) : b q = productCoordinate q := by
    cases q with
    | inl q =>
      exact Prod.ext (by simp [b, productCoordinate, Pi.basisFun_apply])
        (by simp [b, productCoordinate])
    | inr q =>
      exact Prod.ext (by simp [b, productCoordinate])
        (by simp [b, productCoordinate, Pi.basisFun_apply])
  have hmatrix : LinearMap.toMatrix b c D.toLinearMap = gramTubeMatrixOfDerivative D := by
    ext p q
    rw [LinearMap.toMatrix_apply, hcolumn]
    rfl
  have hunit : IsUnit (LinearMap.toMatrix b c D.toLinearMap).det := by
    rw [hmatrix]
    exact isUnit_iff_ne_zero.mpr h
  exact (LinearEquiv.ofIsUnitDet hunit).toContinuousLinearEquiv

@[simp] theorem gramTubeDerivativeContinuousEquiv_toContinuousLinearMap [CompleteSpace K]
    (D : L × V →L[K] M) (h : (gramTubeMatrixOfDerivative D).det ≠ 0) :
    (gramTubeDerivativeContinuousEquiv D h).toContinuousLinearMap = D := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- Lower coordinates followed by normalized upper Gram-error coordinates. -/
def gramTubeSourceBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (Lower n ⊕ Upper n) R ((Lower n → R) × (Upper n → R)) :=
  (Pi.basisFun R (Lower n)).prod (Pi.basisFun R (Upper n))

/-- Ambient matrix entries in the same order as the field Jacobian. -/
def gramTubeTargetBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (Lower n ⊕ Upper n) R (Matrix (Fin n) (Fin n) R) :=
  (Matrix.stdBasis R (Fin n) (Fin n)).reindex (entryIndex n).symm

/-- Restrict the field derivative, entry by entry, to the coefficient
lattice of the chart and the ambient matrix lattice. -/
def gramTubeIntegralDerivative (A : Subring K) (D : L × V →L[K] M)
    (hD : ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) → ∀ a b, D v a b ∈ A) :
    ((Lower n → A) × (Upper n → A)) →ₗ[A] Matrix (Fin n) (Fin n) A := by
  let incl : ((Lower n → A) × (Upper n → A)) → L × V :=
    fun v => (fun q => (v.1 q : K), fun q => (v.2 q : K))
  refine
    { toFun := fun v a b => ⟨D (incl v) a b,
        hD (incl v) (fun q => (v.1 q).property) (fun q => (v.2 q).property) a b⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    change D (incl (x + y)) a b = D (incl x) a b + D (incl y) a b
    have h : incl (x + y) = incl x + incl y := rfl
    rw [h, map_add, Matrix.add_apply]
  · intro r x
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    change D (incl (r • x)) a b = (r : K) * D (incl x) a b
    have h : incl (r • x) = (r : K) • incl x := rfl
    rw [h, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- The restricted map evaluates to the derivative on every integral
coordinate pair. -/
theorem gramTubeIntegralDerivative_apply (A : Subring K) (D : L × V →L[K] M)
    (hD : ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) → ∀ a b, D v a b ∈ A)
    (v : (Lower n → A) × (Upper n → A)) (a b : Fin n) :
    ((gramTubeIntegralDerivative A D hD v a b : A) : K) =
      D (fun q => (v.1 q : K), fun q => (v.2 q : K)) a b := rfl

/-- Coefficient inclusion sends the restricted derivative matrix to the very
same field Jacobian used for the strict product chart. -/
theorem gramTubeIntegralDerivative_matrix (A : Subring K) (D : L × V →L[K] M)
    (hD : ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) → ∀ a b, D v a b ∈ A) :
    A.subtype.mapMatrix (LinearMap.toMatrix (gramTubeSourceBasis A n) (gramTubeTargetBasis A n)
      (gramTubeIntegralDerivative A D hD)) = gramTubeMatrixOfDerivative D := by
  ext p q
  let b := gramTubeSourceBasis A n
  have hcolumn : ((fun i => ((b q).1 i : K)), (fun i => ((b q).2 i : K))) =
      productCoordinate q := by
    cases q with
    | inl q =>
      apply Prod.ext <;> funext i
      · by_cases h : i = q <;>
          simp [b, gramTubeSourceBasis, productCoordinate, Pi.basisFun_apply, Pi.single_apply, h]
      · simp [b, gramTubeSourceBasis, productCoordinate]
    | inr q =>
      apply Prod.ext <;> funext i
      · simp [b, gramTubeSourceBasis, productCoordinate]
      · by_cases h : i = q <;>
          simp [b, gramTubeSourceBasis, productCoordinate, Pi.basisFun_apply, Pi.single_apply, h]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  change D ((fun i => ((b q).1 i : K)), (fun i => ((b q).2 i : K)))
    (entryIndex n p).1 (entryIndex n p).2 = _
  exact congrArg (fun v : L × V => D v (entryIndex n p).1 (entryIndex n p).2) hcolumn

/-- The determinant of the restricted map is the base-field determinant
under coefficient inclusion. -/
theorem gramTubeIntegralDerivative_det (A : Subring K) (D : L × V →L[K] M)
    (hD : ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) → ∀ a b, D v a b ∈ A) :
    (((LinearMap.toMatrix (gramTubeSourceBasis A n) (gramTubeTargetBasis A n)
      (gramTubeIntegralDerivative A D hD)).det : A) : K) = (gramTubeMatrixOfDerivative D).det := by
  exact (A.subtype.map_det _).trans (congrArg Matrix.det (gramTubeIntegralDerivative_matrix A D hD))

end LocalDensity.Odd.GramTransverseCoordinates
