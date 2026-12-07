import LocalDensityMass.Geometry.Components.OddComponents.TwistDescentAlgebra
import Mathlib.Tactic.ComputeDegree

/-! Descent of aP in `lem:auxiliary-plane-twist`.

Over the same root-adjoined ring A[θ] = A[X]/(X^2+X-τ) of `AuxiliaryPlaneTwist`, with the same
θ, `twistSigma` and `twistMatrixP`:
* every element is uniquely c + dθ with c, d in A, and A embeds in A[θ];
* sigma ∘ sigma = id, and sigma(z) = z iff z comes from A. Comparing the constant coordinates
 of c + dθ and sigma(c + dθ) = (c - d) - dθ gives d = 0. No division by 2 is used;
* a sigma-invariant matrix over A[θ] descends to A;
* for a naive point a over A[θ] with the explicit premise sigma(a) R = a, the matrix aP
 and its inverse descend, and they give an integral A-isometry M^tau -> M whose matrix maps
 to aP (source: "the isometry aP is Galois invariant ... And descends"). -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix Polynomial
universe u v

/-- A matrix inverse of a map-fixed matrix is map-fixed. -/
theorem matrix_map_inverse_fixed {m : Type*} [Fintype m] [DecidableEq m] {T : Type*}
    [CommRing T] (f : T →+* T) (M N : Matrix m m T) (hM : M.map f = M) (h1 : M * N = 1)
    (h2 : N * M = 1) : N.map f = N := by
  have hl : N.map f * M = 1 := by
    calc N.map f * M = N.map f * M.map f := by rw [hM]
      _ = (N * M).map f := Matrix.map_mul.symm
      _ = 1 := by rw [h2, Matrix.map_one f (map_zero f) (map_one f)]
  calc N.map f = N.map f * (M * N) := by rw [h1, Matrix.mul_one]
    _ = N.map f * M * N := by rw [Matrix.mul_assoc]
    _ = N := by rw [hl, Matrix.one_mul]

variable {A F : Type u} {κ : Type v} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}

section TwistRing
variable (τ : A)

theorem twistPolynomial_natDegree : (twistPolynomial τ).natDegree = 2 := by
  unfold twistPolynomial
  compute_degree!

theorem twistPolynomial_monic : (twistPolynomial τ).Monic := by
  unfold twistPolynomial
  monicity!

theorem twistPolynomial_ne_one : twistPolynomial τ ≠ 1 := by
  intro h
  have h2 := twistPolynomial_natDegree τ
  rw [h, natDegree_one] at h2
  exact absurd h2 (by norm_num)

/-- Every element of the same root-adjoined ring is c + dθ with c, d in A. -/
theorem twistRing_exists_coords (z : TwistRing τ) :
    ∃ c d : A, algebraMap A (TwistRing τ) c + algebraMap A (TwistRing τ) d * theta τ = z := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hle : (p %ₘ twistPolynomial τ).natDegree ≤ 1 := by
    have h := natDegree_modByMonic_lt p (twistPolynomial_monic τ) (twistPolynomial_ne_one τ)
    rw [twistPolynomial_natDegree] at h
    omega
  have hrep := eq_X_add_C_of_natDegree_le_one hle
  have hmk : AdjoinRoot.mk (twistPolynomial τ) p =
      AdjoinRoot.mk (twistPolynomial τ) (p %ₘ twistPolynomial τ) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨p /ₘ twistPolynomial τ,
      sub_eq_iff_eq_add'.mpr (modByMonic_add_div p (twistPolynomial τ)).symm⟩
  refine ⟨(p %ₘ twistPolynomial τ).coeff 0, (p %ₘ twistPolynomial τ).coeff 1, ?_⟩
  rw [hmk]
  conv_rhs => rw [hrep]
  rw [map_add, map_mul, add_comm]
  rfl

/-- The coordinates c, d of c + dθ are unique. -/
theorem twistRing_coords_unique {c d c' d' : A}
    (h : algebraMap A (TwistRing τ) c + algebraMap A (TwistRing τ) d * theta τ =
      algebraMap A (TwistRing τ) c' + algebraMap A (TwistRing τ) d' * theta τ) :
    c = c' ∧ d = d' := by
  have e1 : AdjoinRoot.mk (twistPolynomial τ) (C (d - d') * X + C (c - c')) =
      algebraMap A (TwistRing τ) (d - d') * theta τ + algebraMap A (TwistRing τ) (c - c') := by
    rw [map_add, map_mul]
    rfl
  have h0 : AdjoinRoot.mk (twistPolynomial τ) (C (d - d') * X + C (c - c')) =
      (algebraMap A (TwistRing τ) c + algebraMap A (TwistRing τ) d * theta τ) -
        (algebraMap A (TwistRing τ) c' + algebraMap A (TwistRing τ) d' * theta τ) := by
    rw [e1, map_sub, map_sub]
    ring
  rw [h, sub_self, AdjoinRoot.mk_eq_zero] at h0
  have hz := eq_zero_of_dvd_of_natDegree_lt h0 (by
    rw [twistPolynomial_natDegree]
    exact lt_of_le_of_lt natDegree_linear_le (by norm_num))
  have h0c := congrArg (fun q => q.coeff 0) hz
  have h1c := congrArg (fun q => q.coeff 1) hz
  simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h0c h1c
  first
    | exact ⟨h0c, h1c⟩
    | exact ⟨sub_eq_zero.mp h0c, sub_eq_zero.mp h1c⟩

/-- A embeds in the same root-adjoined ring. -/
theorem twistRing_algebraMap_injective : Function.Injective (algebraMap A (TwistRing τ)) := by
  intro c c' h
  exact (twistRing_coords_unique τ (c := c) (d := 0) (c' := c') (d' := 0) (by rw [h])).1

/-- sigma on coordinates: sigma(c + dθ) = (c - d) + (-d)θ. -/
theorem twistSigma_coords (c d : A) :
    twistSigma τ (algebraMap A (TwistRing τ) c + algebraMap A (TwistRing τ) d * theta τ) =
      algebraMap A (TwistRing τ) (c - d) + algebraMap A (TwistRing τ) (-d) * theta τ := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, sigma_theta, map_sub, map_neg]
  ring

/-- sigma is an involution of the same ring. -/
theorem twistSigma_twistSigma (z : TwistRing τ) : twistSigma τ (twistSigma τ z) = z := by
  have h : (twistSigma τ).comp (twistSigma τ) = AlgHom.id A (TwistRing τ) := by
    apply AdjoinRoot.algHom_ext
    change twistSigma τ (twistSigma τ (theta τ)) = theta τ
    rw [sigma_theta, map_sub, map_neg, map_one, sigma_theta]
    ring
  exact DFunLike.congr_fun h z

/-- The sigma-fixed elements are exactly the image of A. -/
theorem twistSigma_eq_self_iff (z : TwistRing τ) :
    twistSigma τ z = z ↔ ∃ c : A, algebraMap A (TwistRing τ) c = z := by
  constructor
  · intro hz
    obtain ⟨c, d, rfl⟩ := twistRing_exists_coords τ z
    rw [twistSigma_coords] at hz
    obtain ⟨h1, -⟩ := twistRing_coords_unique τ hz
    have hd : d = 0 := by linear_combination -h1
    exact ⟨c, by rw [hd, map_zero, zero_mul, add_zero]⟩
  · rintro ⟨c, rfl⟩
    exact (twistSigma τ).commutes c

/-- A sigma-invariant matrix over the same ring descends to A. -/
theorem twistMatrix_descends {m m' : Type*} (M : Matrix m m' (TwistRing τ))
    (hM : M.map (twistSigma τ) = M) :
    ∃ B : Matrix m m' A, B.map (algebraMap A (TwistRing τ)) = M := by
  have h : ∀ i j, ∃ b : A, algebraMap A (TwistRing τ) b = M i j := fun i j =>
    (twistSigma_eq_self_iff τ (M i j)).mp (congrFun (congrFun hM i) j)
  choose B hB using h
  exact ⟨Matrix.of B, Matrix.ext hB⟩

end TwistRing

variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ)

/-- For a naive point a over the same ring with sigma(a) R = a, the same matrix aP is
sigma-invariant (source: sigma(aP) = sigma(a) R P = aP). -/
theorem twistDescent_aP_invariant (τ : A)
    (a : NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram (TwistRing τ))
    (ha : NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (twistSigma τ) a *
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram
        (Algebra.ofId A (TwistRing τ)) (twistInvolutionNaivePoint D L t) = a) :
    (a.matrix * twistMatrixP D L t τ).map (twistSigma τ) = a.matrix * twistMatrixP D L t τ := by
  refine twistDescent_matrix_invariant D L t (twistSigma τ) a (twistMatrixP D L t τ) ha ?_
  rw [twistMatrixP_sigma, ← twistInvolutionNaivePoint_matrix]
  rfl

/-- Source final step: with the explicit premise sigma(a) R = a, the matrix aP and its inverse
descend to A and give an integral A-isometry M^tau -> M whose matrix maps to aP. -/
theorem twistDescent_isometry (τ : A)
    (a : NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram (TwistRing τ))
    (ha : NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (twistSigma τ) a *
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram
        (Algebra.ofId A (TwistRing τ)) (twistInvolutionNaivePoint D L t) = a) :
    ∃ e : (multiTwistedSum D L t τ).IntegralIsometry (multiHyperbolicSum D L t),
      (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap).map (algebraMap A (TwistRing τ)) =
        a.matrix * twistMatrixP D L t τ := by
  have hM := twistDescent_aP_invariant D L t τ a ha
  obtain ⟨B, hB⟩ := twistMatrix_descends τ (a.matrix * twistMatrixP D L t τ) hM
  have hu := twistMatrixP_isUnit D L t τ
  obtain ⟨N, h1, h2⟩ : ∃ N : Matrix (Fin (n+2*k)) (Fin (n+2*k)) (TwistRing τ),
      a.matrix * twistMatrixP D L t τ * N = 1 ∧ N * (a.matrix * twistMatrixP D L t τ) = 1 := by
    refine ⟨(↑hu.unit⁻¹ : Matrix (Fin (n+2*k)) (Fin (n+2*k)) (TwistRing τ)) * a.inverse, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (twistMatrixP D L t τ), hu.mul_val_inv, one_mul,
        a.mul_inverse]
    · rw [mul_assoc, ← mul_assoc a.inverse, a.inverse_mul, one_mul, hu.val_inv_mul]
  have hNfix : N.map (twistSigma τ) = N :=
    matrix_map_inverse_fixed (twistSigma τ).toRingHom _ N hM h1 h2
  obtain ⟨B', hB'⟩ := twistMatrix_descends τ N hNfix
  have hinj : Function.Injective (fun M : Matrix (Fin (n+2*k)) (Fin (n+2*k)) A =>
      M.map (algebraMap A (TwistRing τ))) :=
    Matrix.map_injective (twistRing_algebraMap_injective τ)
  have hBB' : B * B' = 1 := by
    apply hinj
    show (B * B').map (algebraMap A (TwistRing τ)) =
      (1 : Matrix (Fin (n+2*k)) (Fin (n+2*k)) A).map (algebraMap A (TwistRing τ))
    rw [Matrix.map_mul, hB, hB', h1, Matrix.map_one (algebraMap A (TwistRing τ)) (map_zero _) (map_one _)]
  have hB'B : B' * B = 1 := by
    apply hinj
    show (B' * B).map (algebraMap A (TwistRing τ)) =
      (1 : Matrix (Fin (n+2*k)) (Fin (n+2*k)) A).map (algebraMap A (TwistRing τ))
    rw [Matrix.map_mul, hB, hB', h2, Matrix.map_one (algebraMap A (TwistRing τ)) (map_zero _) (map_one _)]
  have hiso : (a.matrix * twistMatrixP D L t τ)ᵀ *
      (multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ)) *
        (a.matrix * twistMatrixP D L t τ) =
      (multiTwistedSum D L t τ).gram.map (algebraMap A (TwistRing τ)) := by
    rw [Matrix.transpose_mul]
    calc (twistMatrixP D L t τ)ᵀ * a.matrixᵀ *
          (multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ)) *
            (a.matrix * twistMatrixP D L t τ) =
        (twistMatrixP D L t τ)ᵀ * (a.matrixᵀ *
          (multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ)) * a.matrix) *
            twistMatrixP D L t τ := by simp only [Matrix.mul_assoc]
      _ = (twistMatrixP D L t τ)ᵀ *
          (multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ)) *
            twistMatrixP D L t τ := by rw [a.gram_eq]
      _ = (multiTwistedSum D L t τ).gram.map (algebraMap A (TwistRing τ)) :=
        twistMatrixP_isometry D L t τ
  have hBiso : Bᵀ * (multiHyperbolicSum D L t).gram * B = (multiTwistedSum D L t τ).gram := by
    apply hinj
    show (Bᵀ * (multiHyperbolicSum D L t).gram * B).map (algebraMap A (TwistRing τ)) =
      (multiTwistedSum D L t τ).gram.map (algebraMap A (TwistRing τ))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hB]
    exact hiso
  refine ⟨{ toLinearEquiv := LinearEquiv.ofLinear (Matrix.toLin' B) (Matrix.toLin' B') ?_ ?_,
            map_app' := ?_ }, ?_⟩
  · rw [← Matrix.toLin'_mul, hBB', Matrix.toLin'_one]
  · rw [← Matrix.toLin'_mul, hB'B, Matrix.toLin'_one]
  · intro x
    change (multiHyperbolicSum D L t).h (Matrix.toLin' B x) (Matrix.toLin' B x) =
      (multiTwistedSum D L t τ).h x x
    have hc := Matrix.toBilin'_comp (multiHyperbolicSum D L t).gram B B
    rw [hBiso] at hc
    exact DFunLike.congr_fun (DFunLike.congr_fun hc x) x
  · change (LinearMap.toMatrix' (Matrix.toLin' B)).map (algebraMap A (TwistRing τ)) = _
    rw [LinearMap.toMatrix'_toLin', hB]

/-- Source conclusion of lem:auxiliary-plane-twist, CONDITIONAL on the existence of a naive point a over the same ring with sigma(a) R = a: M^tau and M are A-isometric. -/
theorem multiTwistedSum_isometric_of_descent (τ : A)
    (h : ∃ a : NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram (TwistRing τ),
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (twistSigma τ) a *
        NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram
          (Algebra.ofId A (TwistRing τ)) (twistInvolutionNaivePoint D L t) = a) :
    Nonempty ((multiTwistedSum D L t τ).IntegralIsometry (multiHyperbolicSum D L t)) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e, -⟩ := twistDescent_isometry D L t τ a ha
  exact ⟨e⟩

end LocalDensityMass.BasedLattice
