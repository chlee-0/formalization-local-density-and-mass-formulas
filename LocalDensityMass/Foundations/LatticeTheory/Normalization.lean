module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Ring-general normalization, before any local-field or density comparison. -/

namespace LocalDensityMass

open LinearMap (BilinForm)

section Bilinear
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The paper's `Q(x) = h(x,x)` has polar form `2h`, including over a DVR
where division by two is unavailable. -/
theorem paper_polar (h : BilinForm R M) (hs : h.IsSymm) (x y : M) :
    QuadraticMap.polar h.toQuadraticMap x y = 2 * h x y := by
  rw [LinearMap.BilinMap.polar_toQuadraticMap, ← hs.eq x y]
  ring

/-- Reducing `h(x,x)` before the paper's division by `2π^i` loses its polar
form in characteristic two. This is not a nondegeneracy claim for `V_i`. -/
theorem paper_polar_charTwo [CharP R 2]
    (h : BilinForm R M) (hs : h.IsSymm) (x y : M) :
    QuadraticMap.polar h.toQuadraticMap x y = 0 := by
  have htwo : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
  rw [paper_polar h hs, htwo, zero_mul]
end Bilinear

section Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem matrix_bilin_symmetric (H : Matrix ι ι R) (hs : H.IsSymm) :
    H.toBilin'.IsSymm := by
  constructor
  intro x y
  simp only [Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs.apply j i]
  ring

/-- The polar Gram matrix `2H` corresponding to the paper's integral Gram `H`. -/
def polarGram (H : Matrix ι ι R) : Matrix ι ι R := (2 : R) • H

theorem polarGram_bilin (H : Matrix ι ι R) (x y : ι → R) :
    (polarGram H).toBilin' x y = 2 * H.toBilin' x y := by
  unfold polarGram
  rw [map_smul]
  rfl

/-- The polar form of the quadratic form of `H` is given by the matrix `2H`. -/
theorem matrix_paper_polar (H : Matrix ι ι R) (hs : H.IsSymm) (x y : ι → R) :
    QuadraticMap.polar H.toBilin'.toQuadraticMap x y =
      (polarGram H).toBilin' x y := by
  rw [paper_polar H.toBilin' (matrix_bilin_symmetric H hs), polarGram_bilin]
end Matrix

section Field
variable {F ι : Type*} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]

/-- In a field of characteristic zero, `xᵀ(2H)x/2` recovers `h(x,x)`. -/
theorem polarGram_half_diagonal (H : Matrix ι ι F) (x : ι → F) :
    (polarGram H).toBilin' x x / 2 = H.toBilin'.toQuadraticMap x := by
  rw [polarGram_bilin, LinearMap.BilinMap.toQuadraticMap_apply]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))
end Field

end LocalDensityMass
