import LocalDensityMass.MassFormula.DualCovolume

/-! The relative index of the half-polar dual, using the two covolumes
of the same presentations. -/

noncomputable section

open NumberField Matrix
open scoped Matrix nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.LatCovol (covol mem_presGrp presGrp relIndex_presGrp)
open QuadFormsKB.OMeara (dual mem_dual mem_iSup_smul_span_iff_exists span_adapted)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem pseudobasis_toAddSubgroup
    (P : Matrix (Fin n) (Fin n) F) (a : Fin n → FracIdeal F) :
    (⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {P.col i}).toAddSubgroup =
      presGrp P a := by
  have hmulVec (x : Fin n → F) : P *ᵥ x = ∑ i, x i • P.col i := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (P j i) (x i)
  ext y
  rw [Submodule.mem_toAddSubgroup, mem_iSup_smul_span_iff_exists, mem_presGrp]
  simp only [hmulVec] <;> rfl

private theorem coe_inverse_ideal (a : FracIdeal F) :
    ((a⁻¹).val : Submodule (𝓞 F) F) = 1 / (a.val : Submodule (𝓞 F) F) := by
  rw [Units.val_inv_eq_inv_val, ← one_div, FractionalIdeal.coe_div a.ne_zero,
    FractionalIdeal.coe_one]

variable [IsTotallyReal F] [Invertible (2 : F)]

/-- The index of an integral lattice in its half-polar dual is the
square of its covolume times the absolute norm of the ambient Gram determinant. -/
theorem relIndex_dual_eq_covol_sq_mul_detNorm
    (Q : QuadForm F n) (H : Matrix (Fin n) (Fin n) F)
    (hQ : Q.hessian = (2 : F) • H) (hH : IsUnit H.det)
    (L : Submodule (𝓞 F) (Fin n → F))
    (P : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hL : L = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {P.val.col i})
    (hInt : ∀ x ∈ L, ∀ y ∈ L, H.toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) :
    (L.toAddSubgroup.relIndex (dual Q.toQuadraticForm L).toAddSubgroup : ℝ) =
      covol P.val a ^ 2 * |((Algebra.norm ℚ H.det : ℚ) : ℝ)| := by
  let W := H⁻¹ * (P.valᵀ)⁻¹
  let J (i : Fin n) : Submodule (𝓞 F) F := (a i).val
  have hJ (i : Fin n) : (J i).FG ∧ J i ≠ ⊥ := by
    refine ⟨FractionalIdeal.fg_of_isNoetherianRing le_rfl (a i).val, ?_⟩
    intro hz
    apply (a i).ne_zero
    apply FractionalIdeal.coeToSubmodule_injective
    exact hz.trans FractionalIdeal.coe_zero.symm
  obtain ⟨hDual, hDet⟩ := dual_eq_pseudobasis Q H hQ hH P J hJ
  have hOrigGrp : L.toAddSubgroup = presGrp P.val a := by
    rw [hL, pseudobasis_toAddSubgroup]
  have hInv (i : Fin n) : 1 / J i = ((a i)⁻¹).val :=
    (coe_inverse_ideal (a i)).symm
  have hDualGrp : (dual Q.toQuadraticForm L).toAddSubgroup = presGrp W (fun i => (a i)⁻¹) := by
    rw [hL, hDual]
    simpa only [hInv] using pseudobasis_toAddSubgroup W (fun i => (a i)⁻¹)
  have hFull : Submodule.span F (L : Set (Fin n → F)) = ⊤ := by
    rw [hL, span_adapted J (fun i => (hJ i).2) P.val.col]
    exact (Matrix.linearIndependent_col_iff_isUnit.mpr P.isUnit).span_eq_top_of_card_eq_finrank'
      (by simp [Module.finrank_pi])
  have hInclusion : L ≤ dual Q.toQuadraticForm L := by
    intro x hx
    refine (mem_dual Q.toQuadraticForm).mpr ⟨?_, fun y hy => ?_⟩
    · rw [hFull]
      exact Submodule.mem_top
    · rw [bilinear_eq_gram Q H hQ]
      exact hInt x hx y hy
  have hGrpInclusion : presGrp P.val a ≤ presGrp W (fun i => (a i)⁻¹) := by
    rw [← hOrigGrp, ← hDualGrp]
    exact fun _ hx => hInclusion hx
  have hPdet := (P.isUnit.map Matrix.detMonoidHom).ne_zero
  have hWdet : W.det ≠ 0 := by
    intro hzero
    have hdet : P.val.det * W.det * H.det = 1 := hDet
    simp [hzero] at hdet
  have hIndex := relIndex_presGrp hPdet hWdet hGrpInclusion
  have hCovol := covol_dual_pseudobasis Q H hQ hH P a
  let r : ℝ := (presGrp P.val a).relIndex (presGrp W (fun i => (a i)⁻¹))
  rw [hOrigGrp, hDualGrp]
  change r = covol P.val a ^ 2 * |((Algebra.norm ℚ H.det : ℚ) : ℝ)|
  calc
    r = r * (covol P.val a * covol W (fun i => (a i)⁻¹) *
        |((Algebra.norm ℚ H.det : ℚ) : ℝ)|) := by rw [hCovol, mul_one]
    _ = covol P.val a * (r * covol W (fun i => (a i)⁻¹)) *
        |((Algebra.norm ℚ H.det : ℚ) : ℝ)| := by ring
    _ = covol P.val a ^ 2 * |((Algebra.norm ℚ H.det : ℚ) : ℝ)| := by
      rw [show r * covol W (fun i => (a i)⁻¹) = covol P.val a from hIndex, pow_two]

end LocalDensityMass.MassFormula
