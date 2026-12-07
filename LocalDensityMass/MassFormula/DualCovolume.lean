import LocalDensityMass.MassFormula.DualPseudobasis
import QuadFormsKB.Tamagawa.LatCovolNF
import QuadFormsKB.Tamagawa.QuatEpsteinNF

/-! The ambient determinant and the two covolumes of the exact pseudobases
for an integral lattice and its O'Meara dual. -/

noncomputable section

open NumberField Matrix
open scoped Matrix nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.IdeleClass (FracIdeal idealNorm)
open QuadFormsKB.LatCovol (covol)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Invertible (2 : F)]
variable {n : ℕ}

private theorem idealNorm_mul_inverse (a : FracIdeal F) :
    idealNorm F a * idealNorm F a⁻¹ = 1 := by
  calc
    idealNorm F a * idealNorm F a⁻¹ = idealNorm F (a * a⁻¹) :=
      (QuadFormsKB.QuatOrder.Gen.idealNorm_mul_cls a a⁻¹).symm
    _ = 1 := by rw [mul_inv_cancel]; simp [idealNorm]

/-- The two pseudobases of the half-polar dual have reciprocal
coefficient ideal norms. Their covolume product times the absolute
ambient Gram determinant norm is one. -/
theorem covol_dual_pseudobasis
    (Q : QuadForm F n) (H : Matrix (Fin n) (Fin n) F)
    (hQ : Q.hessian = (2 : F) • H) (hH : IsUnit H.det)
    (P : GL (Fin n) F) (a : Fin n → FracIdeal F) :
    covol P.val a * covol (H⁻¹ * (P.valᵀ)⁻¹) (fun i => (a i)⁻¹) *
      |((Algebra.norm ℚ H.det : ℚ) : ℝ)| = 1 := by
  let I (i : Fin n) : FractionalIdeal (𝓞 F)⁰ F := (a i).val
  let J (i : Fin n) : Submodule (𝓞 F) F := I i
  have hJ (i : Fin n) : (J i).FG ∧ J i ≠ ⊥ := by
    refine ⟨FractionalIdeal.fg_of_isNoetherianRing le_rfl (I i), ?_⟩
    intro hz
    apply (a i).ne_zero
    apply FractionalIdeal.coeToSubmodule_injective
    exact hz.trans FractionalIdeal.coe_zero.symm
  let W := H⁻¹ * (P.valᵀ)⁻¹
  have hdet : P.val.det * W.det * H.det = 1 := (dual_eq_pseudobasis Q H hQ hH P J hJ).2
  have hNorm := congrArg (fun x : F => |((Algebra.norm ℚ x : ℚ) : ℝ)|) hdet
  simp only [map_mul, Rat.cast_mul, abs_mul, map_one, Rat.cast_one, abs_one] at hNorm
  have hIdeals : (∏ i, idealNorm F (a i)) * (∏ i, idealNorm F (a i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => idealNorm_mul_inverse (a i)
  change covol P.val a * covol W (fun i => (a i)⁻¹) * |((Algebra.norm ℚ H.det : ℚ) : ℝ)| = 1
  calc
    _ = (|((Algebra.norm ℚ P.val.det : ℚ) : ℝ)| * |((Algebra.norm ℚ W.det : ℚ) : ℝ)| *
        |((Algebra.norm ℚ H.det : ℚ) : ℝ)|) *
        ((∏ i, idealNorm F (a i)) * (∏ i, idealNorm F (a i)⁻¹)) := by unfold covol; ring
    _ = 1 := by rw [hNorm, hIdeals, one_mul]

end LocalDensityMass.MassFormula
