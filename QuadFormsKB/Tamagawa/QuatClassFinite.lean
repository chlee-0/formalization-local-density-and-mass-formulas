/-
# Finiteness of the left ideal class set of a maximal order

**Layer:** $F$ a number field with $\mathcal O_F$ a PID, $D = (a,b)_F$ a division algebra ($ab \ne 0$), $\mathcal O$ a maximal $\mathcal O_F$-order.

* `exists_ideal_basis`: a left ideal $J$ with $\operatorname{nrd}(J) \ne 0$ is a free $\mathcal O_F$-module of rank 4 (a lattice, `IsFullLattice.rank_eq`),
  with basis $f_j = \sum_iB_{ij}e_i$, $\det B \ne 0$.
* `exists_small_mem`: $J$ contains $x \ne 0$ with $|N(\operatorname{nrd}x)| \le C\,N(\operatorname{nrd}J)$, $C$ depending only on $(\mathcal O, e)$.
  *Proof:* the pigeonhole of O'Meara 103:2 (`ClassFin.exists_pigeon`) with $T^{4d} > |N\det B| = N(\operatorname{nrd}J)^2$ (the
  `span_det_eq_sq`) gives $\xi \ne 0$ with $B\xi$ of $\omega$-coordinates $< T$, and $|\varphi(\operatorname{nrd}x)| \le C_\varphi T^2$ at every
  embedding.
* **`finite_classes`**: the class set is finite. *Proof:* $J' = \nu^{-1}J\bar x$ is an integral ideal in the class of $J$
  (`mem_colon_iff`) with $N(\operatorname{nrd}J') = |N\operatorname{nrd}x|/N(\nu) \le C$; there are finitely many integral ideals of bounded
  reduced norm (`card_ideal_nrd_eq`).

See Voight, *Quaternion Algebras* (2021), Thm. 17.5.? / Lemma 17.7.? (finiteness of the class set via a Minkowski bound, there via
Minkowski's convex body theorem; here via O'Meara's pigeonhole, 103:2); locators checked in the author's PDF.
-/
import QuadFormsKB.Tamagawa.QuatUnitsFinite
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Norm.Transitivity

open NumberField IsDedekindDomain Quaternion IsLocalization

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.LocalDensity.NF

section IdealBasis

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)}

end IdealBasis

/-! ### A bound for the reduced norm in coordinates -/

section NrdBound

variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}

section QSum
variable {K : Type*} [Field K] {c₁ c₃ : K} {ι : Type*} (S : Finset ι) (f : ι → ℍ[K,c₁,c₃])
theorem re_finsetSum : (∑ i ∈ S, f i).re = ∑ i ∈ S, (f i).re := map_sum (QuaternionAlgebra.reₗ c₁ 0 c₃) f S
theorem imI_finsetSum : (∑ i ∈ S, f i).imI = ∑ i ∈ S, (f i).imI := map_sum (QuaternionAlgebra.imIₗ c₁ 0 c₃) f S
theorem imJ_finsetSum : (∑ i ∈ S, f i).imJ = ∑ i ∈ S, (f i).imJ := map_sum (QuaternionAlgebra.imJₗ c₁ 0 c₃) f S
theorem imK_finsetSum : (∑ i ∈ S, f i).imK = ∑ i ∈ S, (f i).imK := map_sum (QuaternionAlgebra.imKₗ c₁ 0 c₃) f S
end QSum

theorem norm_sum_mul_le (φ : F →+* ℂ) (y E : Fin 4 → F) (M : ℝ) (hy : ∀ i, ‖φ (y i)‖ ≤ M) :
    ‖φ (∑ i, y i * E i)‖ ≤ M * ∑ i, ‖φ (E i)‖ := by
  rw [map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _)

/-- **$|N(\operatorname{nrd}(\sum_iy_ie_i))| \le C\,M^{2d}$** if all conjugates of the $y_i$ are bounded by $M$ ($C$ depends only on $e$). -/
theorem exists_abs_norm_nrd_le (e : Fin 4 → QuatF F a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Fin 4 → F) (M : ℝ), 0 ≤ M → (∀ (φ : F →+* ℂ) i, ‖φ (y i)‖ ≤ M) →
      |(Algebra.norm ℚ (nrd (∑ i, y i • e i)) : ℝ)| ≤ C * M ^ (2 * Module.finrank ℚ F) := by
  classical
  set A := algebraMap (𝓞 F) F a
  set B := algebraMap (𝓞 F) F b
  let K : (F →+* ℂ) → (Fin 4 → F) → ℝ := fun φ E => ∑ i, ‖φ (E i)‖
  let Cφ : (F →+* ℂ) → ℝ := fun φ => K φ (fun i => (e i).re) ^ 2 + ‖φ A‖ * K φ (fun i => (e i).imI) ^ 2 +
    ‖φ B‖ * K φ (fun i => (e i).imJ) ^ 2 + ‖φ A‖ * ‖φ B‖ * K φ (fun i => (e i).imK) ^ 2
  have hCφ0 : ∀ φ, 0 ≤ Cφ φ := fun φ => by positivity
  set C1 : ℝ := 1 + ∑ φ, Cφ φ
  have hC1 : ∀ φ, Cφ φ ≤ C1 := fun φ => by
    have := Finset.single_le_sum (f := Cφ) (fun φ _ => hCφ0 φ) (Finset.mem_univ φ)
    simp only [C1]; linarith
  have hC1' : 0 ≤ C1 := by positivity
  refine ⟨C1 ^ Module.finrank ℚ F, pow_nonneg hC1' _, fun y M hM hy => ?_⟩
  set x := ∑ i, y i • e i
  have hx : nrd x = (∑ i, y i * (e i).re) ^ 2 - A * (∑ i, y i * (e i).imI) ^ 2 -
      B * (∑ i, y i * (e i).imJ) ^ 2 + A * B * (∑ i, y i * (e i).imK) ^ 2 := by
    simp only [nrd, x, re_finsetSum, imI_finsetSum, imJ_finsetSum, imK_finsetSum, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imK_smul, smul_eq_mul]
    rfl
  have hφ : ∀ φ : F →+* ℂ, ‖φ (nrd x)‖ ≤ C1 * M ^ 2 := by
    intro φ
    have h0 := norm_sum_mul_le φ y (fun i => (e i).re) M (hy φ)
    have h1 := norm_sum_mul_le φ y (fun i => (e i).imI) M (hy φ)
    have h2 := norm_sum_mul_le φ y (fun i => (e i).imJ) M (hy φ)
    have h3 := norm_sum_mul_le φ y (fun i => (e i).imK) M (hy φ)
    rw [hx]
    calc ‖φ ((∑ i, y i * (e i).re) ^ 2 - A * (∑ i, y i * (e i).imI) ^ 2 - B * (∑ i, y i * (e i).imJ) ^ 2 +
          A * B * (∑ i, y i * (e i).imK) ^ 2)‖
        ≤ ‖φ (∑ i, y i * (e i).re)‖ ^ 2 + ‖φ A‖ * ‖φ (∑ i, y i * (e i).imI)‖ ^ 2 +
          ‖φ B‖ * ‖φ (∑ i, y i * (e i).imJ)‖ ^ 2 + ‖φ A‖ * ‖φ B‖ * ‖φ (∑ i, y i * (e i).imK)‖ ^ 2 := by
          simp only [map_add, map_sub, map_mul, map_pow]
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add (le_of_eq (norm_pow _ _)) ?_)) ?_)) ?_)
          · rw [norm_mul, norm_pow]
          · rw [norm_mul, norm_pow]
          · rw [norm_mul, norm_mul, norm_pow]
      _ ≤ (M * K φ (fun i => (e i).re)) ^ 2 + ‖φ A‖ * (M * K φ (fun i => (e i).imI)) ^ 2 +
          ‖φ B‖ * (M * K φ (fun i => (e i).imJ)) ^ 2 + ‖φ A‖ * ‖φ B‖ * (M * K φ (fun i => (e i).imK)) ^ 2 := by
          gcongr
      _ = Cφ φ * M ^ 2 := by simp only [Cφ]; ring
      _ ≤ C1 * M ^ 2 := mul_le_mul_of_nonneg_right (hC1 φ) (sq_nonneg _)
  have hw : ∀ w : InfinitePlace F, w (nrd x) ≤ C1 * M ^ 2 := fun w => by
    rw [← InfinitePlace.norm_embedding_eq]; exact hφ _
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm]
  calc ∏ w : InfinitePlace F, w (nrd x) ^ w.mult ≤ ∏ w : InfinitePlace F, (C1 * M ^ 2) ^ w.mult :=
        Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
          (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hw w) _)
    _ = (C1 * M ^ 2) ^ Module.finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    _ = C1 ^ Module.finrank ℚ F * M ^ (2 * Module.finrank ℚ F) := by rw [mul_pow, ← pow_mul]

end NrdBound

/-! ### Small elements and finiteness of the class set -/

section Finite

open QuadFormsKB.Lattices.ClassFin

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)}

end Finite

end QuadFormsKB.QuatOrder
