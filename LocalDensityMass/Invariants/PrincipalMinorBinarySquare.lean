import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

/-! Binary determinant witnesses in the proof of Lemma 7.2, given an
explicit congruence of the Gram matrix. -/

namespace LocalDensityMass.PrincipalMinor

variable {R : Type*} [CommRing R]

/-- The signed binary determinant differs from the square of the off-diagonal
entry by a multiple of four, on the same symmetric even binary Gram. -/
theorem four_dvd_neg_det_binary_sub_square (B : Matrix (Fin 2) (Fin 2) R)
    (hB : B 1 0 = B 0 1) (h₀ : (2 : R) ∣ B 0 0) (h₁ : (2 : R) ∣ B 1 1) :
    (4 : R) ∣ -B.det - (B 0 1)^2 := by
  obtain ⟨a, ha⟩ := h₀
  obtain ⟨c, hc⟩ := h₁
  refine ⟨-a*c, ?_⟩
  rw [Matrix.det_fin_two, hB, ha, hc]
  ring

/-- Multiply the binary witnesses, including the empty product. -/
theorem four_dvd_signed_det_blockDiagonal_sub_square
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Matrix (Fin 2) (Fin 2) R)
    (hB : ∀ i, B i 1 0 = B i 0 1)
    (h₀ : ∀ i, (2 : R) ∣ B i 0 0) (h₁ : ∀ i, (2 : R) ∣ B i 1 1) :
    (4 : R) ∣ (-1 : R)^(Fintype.card ι) * (Matrix.blockDiagonal B).det -
      (∏ i, B i 0 1)^2 := by
  let I : Ideal R := Ideal.span ({4} : Set R)
  let q := Ideal.Quotient.mk I
  have hi (i : ι) : q (-(B i).det) = q ((B i 0 1)^2) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    exact Ideal.mem_span_singleton.mpr
      (four_dvd_neg_det_binary_sub_square (B i) (hB i) (h₀ i) (h₁ i))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  change q ((-1 : R)^(Fintype.card ι) * (Matrix.blockDiagonal B).det) =
    q ((∏ i, B i 0 1)^2)
  calc
    _ = ∏ i, q (-(B i).det) := by
      simp [Matrix.det_blockDiagonal, Finset.prod_neg, map_prod]
    _ = ∏ i, q ((B i 0 1)^2) := Finset.prod_congr rfl (fun i _ => hi i)
    _ = _ := by simp [map_prod, Finset.prod_pow]

private theorem four_dvd_sub_square_cancel_unit (x b : R) (d : Rˣ)
    (h : (4 : R) ∣ (d : R)^2 * x - b^2) :
    (4 : R) ∣ x - (b * (↑d⁻¹ : R))^2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(↑d⁻¹ : R)^2*t, ?_⟩
  calc
    x - (b * (↑d⁻¹ : R))^2 =
        (↑d⁻¹ : R)^2 * ((d : R)^2 * x - b^2) := by
      calc
        _ = ((↑d⁻¹ : R) * (d : R))^2 * x - (b * (↑d⁻¹ : R))^2 := by
          rw [Units.inv_mul]; simp
        _ = _ := by ring
    _ = _ := by rw [ht]; ring

private theorem isUnit_of_four_dvd_sub_square [IsLocalRing R]
    (h₂ : ¬ IsUnit (2 : R)) (x b : R) (hx : IsUnit x)
    (h : (4 : R) ∣ x - b^2) : IsUnit b := by
  obtain ⟨t, ht⟩ := h
  have heq : x = b*b + 2*(2*t) := by
    calc
      x = (x-b^2)+b^2 := by ring
      _ = _ := by rw [ht]; ring
  rw [heq] at hx
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hx with hb | ht
  · exact isUnit_of_mul_isUnit_left hb
  · exact False.elim (h₂ (isUnit_of_mul_isUnit_left ht))

/-- Transport the multiplied binary witness back through the basis matrix.
The unit determinant of that matrix supplies exactly its inverse square factor.
The unimodular determinant forces the resulting witness to be a unit. -/
theorem exists_unit_square_mod_four_of_binary_congruence
    [IsLocalRing R] (h₂ : ¬ IsUnit (2 : R))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M P : Matrix (Fin 2 × ι) (Fin 2 × ι) R)
    (hM : IsUnit M.det) (hP : IsUnit P.det)
    (B : ι → Matrix (Fin 2) (Fin 2) R)
    (hcong : P.transpose * M * P = Matrix.blockDiagonal B)
    (hB : ∀ i, B i 1 0 = B i 0 1)
    (h₀ : ∀ i, (2 : R) ∣ B i 0 0) (h₁ : ∀ i, (2 : R) ∣ B i 1 1) :
    ∃ u : Rˣ, (4 : R) ∣ (-1 : R)^(Fintype.card ι) * M.det - (u : R)^2 := by
  obtain ⟨d, hd⟩ := hP
  have h := four_dvd_signed_det_blockDiagonal_sub_square B hB h₀ h₁
  rw [← hcong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← hd] at h
  have he : (4 : R) ∣ (d : R)^2 *
      ((-1 : R)^(Fintype.card ι) * M.det) - (∏ i, B i 0 1)^2 := by
    convert h using 1 <;> ring
  have herr := four_dvd_sub_square_cancel_unit _ _ d he
  have hx : IsUnit ((-1 : R)^(Fintype.card ι) * M.det) :=
    (isUnit_neg_one.pow _).mul hM
  have hu := isUnit_of_four_dvd_sub_square h₂ _ _ hx herr
  exact ⟨hu.unit, by simpa only [hu.unit_spec] using herr⟩

end LocalDensityMass.PrincipalMinor
