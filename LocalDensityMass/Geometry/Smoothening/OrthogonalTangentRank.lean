import LocalDensityMass.Geometry.Smoothening.OrthogonalDualNumberTangent
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The numerical identity cotangent rank of the Gram model.
Strict upper coordinates give the skew-matrix count, including ranks zero/one.
No Krull-dimension or special-fibre dimension conclusion is asserted here. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.OrthogonalTangentRank
open Matrix
variable (K : Type*) [Field K] [CharZero K] (n : ℕ)

/-- Column j has exactly j strict upper entries. -/
abbrev UpperIndex := (j : Fin n) × Fin j.val

theorem upperIndex_card : Fintype.card (UpperIndex n) = n * (n - 1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n]
  exact Finset.sum_range_id n

/-- The literal skew-matrix submodule, with no diagonal quotient. -/
def skew : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {M | M.transpose = -M}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN
    change M.transpose = -M at hM
    change N.transpose = -N at hN
    change (M+N).transpose = -(M+N)
    rw [transpose_add, hM, hN, neg_add]
  smul_mem' := by
    intro c M hM
    change M.transpose = -M at hM
    change (c • M).transpose = -(c • M)
    rw [transpose_smul, hM, smul_neg]

def fill (f : UpperIndex n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if hij : i < j then f ⟨j, ⟨i.val, hij⟩⟩
    else if hji : j < i then -f ⟨i, ⟨j.val, hji⟩⟩ else 0

theorem fill_transpose (f : UpperIndex n → K) : (fill K n f).transpose = -fill K n f := by
  apply Matrix.ext
  intro i j
  change fill K n f j i = -fill K n f i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [fill, hij, not_lt_of_ge hij.le]
  · simp [fill]
  · simp [fill, hji, not_lt_of_ge hji.le]

/-- Every skew matrix is determined by its strict upper entries. -/
def upperEquiv : skew K n ≃ₗ[K] (UpperIndex n → K) where
  toFun M p := M.val ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩ p.1
  invFun f := ⟨fill K n f, fill_transpose K n f⟩
  left_inv M := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    have hs := congrArg (fun N : Matrix (Fin n) (Fin n) K => N i j) M.property
    change M.val j i = -M.val i j at hs
    change fill K n (fun p => M.val ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩ p.1) i j = M.val i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [fill, hij]
    · have h2 : (2 : K) * M.val i i = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr hs
      have hz : M.val i i = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      simp [fill, hz]
    · simp [fill, hji, not_lt_of_ge hji.le, hs]
  right_inv f := by
    funext p
    rcases p with ⟨j, i⟩
    change fill K n f (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin n) j = f ⟨j, i⟩
    have h : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin n) < j := i.isLt
    simp [fill, h]
  map_add' M N := by funext p; rfl
  map_smul' c M := by funext p; rfl

theorem skew_finrank : Module.finrank K (skew K n) = n * (n - 1) / 2 := by
  rw [(upperEquiv K n).finrank_eq, Module.finrank_pi, upperIndex_card]

/-- Multiplication by the same invertible Gram identifies its whole
linearized kernel with skew matrices. No alternate form or basis is supplied. -/
def gramKernelSkewEquiv (G : Matrix (Fin n) (Fin n) K)
    (hG : G.transpose = G) (hdet : IsUnit G.det) :
    LinearMap.ker (NaiveOrthogonal.identityGramDerivativeLinear G) ≃ₗ[K] skew K n where
  toFun N := ⟨G * N.val,
    (NaiveOrthogonal.identityGramDerivative_eq_zero_iff G N.val hG).mp N.property⟩
  invFun S := ⟨G⁻¹ * S.val, by
    change NaiveOrthogonal.identityGramDerivative G (G⁻¹ * S.val) = 0
    apply (NaiveOrthogonal.identityGramDerivative_eq_zero_iff G _ hG).mpr
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hdet, Matrix.one_mul]
    exact S.property⟩
  left_inv N := by
    apply Subtype.ext
    change G⁻¹ * (G * N.val) = N.val
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hdet, Matrix.one_mul]
  right_inv S := by
    apply Subtype.ext
    change G * (G⁻¹ * S.val) = S.val
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hdet, Matrix.one_mul]
  map_add' N M := by apply Subtype.ext; exact Matrix.mul_add _ _ _
  map_smul' c N := by
    apply Subtype.ext
    change G * (c • N.val) = c • (G * N.val)
    simp [Matrix.mul_smul]

theorem gramKernel_finrank (G : Matrix (Fin n) (Fin n) K)
    (hG : G.transpose = G) (hdet : IsUnit G.det) :
    Module.finrank K (LinearMap.ker (NaiveOrthogonal.identityGramDerivativeLinear G)) =
      n * (n - 1) / 2 :=
  (gramKernelSkewEquiv K n G hG hdet).finrank_eq.trans (skew_finrank K n)
end LocalDensityMass.OrthogonalTangentRank

namespace LocalDensityMass.NaiveOrthogonal
variable {A K : Type*} [CommRing A] [Field K] [CharZero K] [Algebra A K] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)

theorem identityCotangentDual_finrank (hH : H.transpose = H)
    (hdet : IsUnit (H.map (algebraMap A K)).det) :
    letI := identityPointAlgebra H K
    letI := identityPointTower H K
    Module.finrank K ((K ⊗[Ring H] Ω[Ring H⁄A]) →ₗ[K] K) = n * (n - 1) / 2 := by
  letI := identityPointAlgebra H K
  letI := identityPointTower H K
  have hG : (H.map (algebraMap A K)).transpose = H.map (algebraMap A K) := by
    rw [← Matrix.transpose_map, hH]
  exact (identityCotangentDualKernelEquiv H).finrank_eq.trans
    (OrthogonalTangentRank.gramKernel_finrank K n _ hG hdet)

/-- Finite type of the quotient makes its pulled-back
cotangent finite. No finite-dimensionality or dimension certificate is assumed. -/
theorem identityCotangent_finrank (hH : H.transpose = H)
    (hdet : IsUnit (H.map (algebraMap A K)).det) :
    letI := identityPointAlgebra H K
    letI := identityPointTower H K
    Module.finrank K (K ⊗[Ring H] Ω[Ring H⁄A]) = n * (n - 1) / 2 := by
  classical
  letI := identityPointAlgebra H K
  letI := identityPointTower H K
  let V := K ⊗[Ring H] Ω[Ring H⁄A]
  letI : Algebra.FiniteType A (Ring H) := finiteType H
  letI : Module.Finite (Ring H) Ω[Ring H⁄A] := inferInstance
  letI : Module.Finite K V := inferInstance
  have hd : Module.finrank K (V →ₗ[K] K) = Module.finrank K V :=
    (Module.Basis.ofVectorSpace K V).toDualEquiv.symm.finrank_eq
  exact hd.symm.trans (identityCotangentDual_finrank H hH hdet)
end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [CharZero F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

theorem genericIdentityGramKernel_finrank :
    Module.finrank F (LinearMap.ker (NaiveOrthogonal.identityGramDerivativeLinear
      (L.gram.map (algebraMap A F)))) = n * (n - 1) / 2 := by
  apply OrthogonalTangentRank.gramKernel_finrank
  · rw [← Matrix.transpose_map, L.gram_symmetric.eq]
  · exact isUnit_iff_ne_zero.mpr L.generic_det_ne_zero

/-- The integral-coordinate identity fibre over F has the
source numerical rank d, even for rank zero/one and arbitrary ramification.
This is a cotangent finrank statement, not a scheme Krull-dimension equality. -/
theorem genericIdentityCotangent_finrank :
    letI := NaiveOrthogonal.identityPointAlgebra L.gram F
    letI := NaiveOrthogonal.identityPointTower L.gram F
    Module.finrank F (F ⊗[NaiveOrthogonal.Ring L.gram]
      Ω[NaiveOrthogonal.Ring L.gram⁄A]) = n * (n - 1) / 2 :=
  NaiveOrthogonal.identityCotangent_finrank L.gram L.gram_symmetric.eq
    (isUnit_iff_ne_zero.mpr L.generic_det_ne_zero)
end LocalDensityMass.BasedLattice
