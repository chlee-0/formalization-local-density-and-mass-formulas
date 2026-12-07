import LocalDensityMass.MassFormula.LocalProductConvergence
import LocalDensityMass.MassFormula.DualRelativeIndex
import LocalDensityMass.MassFormula.FixedLatIndexSlice

/-! The determinant product on the same local bases that enter the Tamagawa mass. -/

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.LocalDensity
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.LatCovol (covol)
open QuadFormsKB.Lattices (Lat loc locAct std glImage)
open QuadFormsKB.Tamagawa.SiegelSpace
  (exists_isLocModel' locIndex locIndex_eq locIndex_hasFiniteMulSupport
    latIndex latIndex_eq_inv_covol diagLat glImage_diagLat_toAddSubgroup)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

/-- The Tamagawa completion-basis determinant is the local index. -/
theorem norm_det_eq_locIndex (M : Lat F n) (v : Places)
    (P : GL (Fin n) (Fv v))
    (hP : loc v M.1 = locAct v P (std v)) :
    ‖P.val.det‖ = locIndex v M := by
  obtain ⟨A, hA⟩ := exists_isLocModel' v M
  rw [locIndex_eq v hA.2]
  exact norm_det_eq_on_localized_basis v M.1 A P hA.2 hP

/-- The finite-place determinant product on the completion bases
equals the reciprocal covolume of the same lattice pseudobasis. -/
theorem tprod_norm_det_pow_eq_invCovol_pow (M : Lat F n)
    (P : ∀ v : Places, GL (Fin n) (Fv v))
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v))
    (B : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hM : M.1 = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i}) :
    (∏' v : Places, ‖(P v).val.det‖ ^ (n + 1)) = (covol B.val a)⁻¹ ^ (n + 1) := by
  have hGroups : M.1.toAddSubgroup = (glImage B (diagLat a)).toAddSubgroup := by
    rw [hM, pseudobasis_toAddSubgroup, glImage_diagLat_toAddSubgroup]
  have hPresentation : M.1 = glImage B (diagLat a) := by
    ext x
    change x ∈ M.1.toAddSubgroup ↔ x ∈ (glImage B (diagLat a)).toAddSubgroup
    rw [hGroups]
  have hSupport := locIndex_hasFiniteMulSupport M
  calc
    (∏' v : Places, ‖(P v).val.det‖ ^ (n + 1)) =
        ∏' v : Places, locIndex v M ^ (n + 1) :=
      tprod_congr fun v => congrArg (fun t : ℝ => t ^ (n + 1))
        (norm_det_eq_locIndex M v (P v) (hP v))
    _ = latIndex M ^ (n + 1) := by
      have hm : Multipliable (fun v : Places => locIndex v M) :=
        multipliable_of_hasFiniteMulSupport hSupport
      rw [hm.tprod_pow, tprod_eq_finprod (L := SummationFilter.unconditional Places) hSupport, latIndex]
    _ = (covol B.val a)⁻¹ ^ (n + 1) := by rw [latIndex_eq_inv_covol M B a hPresentation]

/-- Split the determinant weights from the Tamagawa local
density product using their finite support and the cofinite comparison. -/
theorem tprod_localDensityForm_mul_norm_det_eq
    (hn0 : n ≠ 0) (hn2 : n ≠ 2) (Q₀ : QuadForm (𝓞 F) n) (hQnd : Q₀.Nondegenerate)
    (M : Lat F n) (P : ∀ v : Places, GL (Fin n) (Fv v))
    (T : ∀ v : Places, QuadForm (𝔬 v) n)
    (hT : ∀ v : Places, (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val)
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v))
    (B : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hM : M.1 = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i}) :
    (∏' v : Places,
      (1 / 2 : ℝ) * DVR.localDensityForm (T v) (T v) (NF.π v) * ‖(P v).val.det‖ ^ (n + 1)) =
      (∏' v : Places, (1 / 2 : ℝ) * DVR.localDensityForm (T v) (T v) (NF.π v)) *
        (covol B.val a)⁻¹ ^ (n + 1) := by
  have hf := multipliable_localDensityForm hn0 hn2 Q₀ hQnd M P T hT hP
  have hDet : Multipliable (fun v : Places => ‖(P v).val.det‖ ^ (n + 1)) :=
    multipliable_of_hasFiniteMulSupport
    (hasFiniteMulSupport_norm_det_pow M P hP)
  rw [hf.tprod_mul hDet, tprod_norm_det_pow_eq_invCovol_pow M P hP B a hM]

end LocalDensityMass.MassFormula
