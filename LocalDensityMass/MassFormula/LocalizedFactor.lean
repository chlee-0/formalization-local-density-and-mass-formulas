import QuadFormsKB.LocalDensity.NFBridge
import QuadFormsKB.LocalDensity.FormDensitySelf
import LocalDensityMass.MassFormula.LocalFactor

/-! Compare the local form in Hanke's basis-product formula with the
bilinear Gram in the same local basis. -/

noncomputable section

open Matrix NumberField IsDedekindDomain
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)

private theorem form_eq_of_hessian_eq {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {n : ℕ} {Q T : QuadForm R n} (h : Q.hessian = T.hessian) : Q = T := by
  apply QuadForm.ext_upper
  intro i j hij
  have hij' := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) h
  change Q.coeff i j + Q.coeff j i = T.coeff i j + T.coeff j i at hij'
  rcases hij.lt_or_eq with hlt | rfl
  · rw [Q.upper hlt, T.upper hlt, add_zero, add_zero] at hij'
    exact hij'
  · rw [← two_mul, ← two_mul] at hij'
    exact mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) hij'

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv

/-- The local form pulled back in `tamagawaKLat_eq_local_gen` is the Hanke
form of the integral bilinear Gram on the very same basis matrix `P`.
The integral Gram condition is the one on the bilinear form (h). -/
theorem localized_form_eq (Q₀ : QuadForm (𝓞 F) n)
    (H₀ : Matrix (Fin n) (Fin n) (𝓞 F)) (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • H₀)
    (P : GL (Fin n) Fv) (T : QuadForm 𝔬 n)
    (hT : T.map ιv = ((QuadFormsKB.LocalDensity.NF.Qp v Q₀).map ιv).compMat P.val)
    (L : BasedLattice 𝔬 Fv n)
    (hGram : L.gram.map ιv = P.valᵀ * ((H₀.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv) * P.val) :
    T = QuadFormsKB.LocalDensity.DVR.dvr_ofMatrix L.gram := by
  have hAmbient : ((QuadFormsKB.LocalDensity.NF.Qp v Q₀).map ιv).hessian =
      (2 : Fv) • ((H₀.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv) := by
    rw [QuadForm.hessian_map, QuadFormsKB.LocalDensity.NF.Qp, QuadForm.hessian_map, hQ₀]
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have hPullback : (T.map ιv).hessian = (2 : Fv) • L.gram.map ιv := by
    rw [hT, QuadForm.hessian_compMat, hAmbient, Matrix.mul_smul, Matrix.smul_mul, ← hGram]
  have hLocal : (QuadFormsKB.LocalDensity.DVR.dvr_ofMatrix L.gram).hessian = (2 : 𝔬) • L.gram := by
    rw [QuadFormsKB.LocalDensity.DVR.dvr_hessian_ofMatrix, L.gram_symmetric.eq, two_smul]
  have hMap : T.hessian.map ιv =
      (QuadFormsKB.LocalDensity.DVR.dvr_ofMatrix L.gram).hessian.map ιv := by
    rw [← QuadForm.hessian_map, hPullback, hLocal]
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  apply form_eq_of_hessian_eq
  ext i j : 1
  exact IsFractionRing.injective 𝔬 Fv
    (congrArg (fun M : Matrix (Fin n) (Fin n) Fv => M i j) hMap)

/-- The literal finite-place density factor in the local-basis product,
evaluated on the same integral bilinear Gram. -/
theorem localized_factor_eq (Q₀ : QuadForm (𝓞 F) n)
    (H₀ : Matrix (Fin n) (Fin n) (𝓞 F)) (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • H₀)
    (P : GL (Fin n) Fv) (T : QuadForm 𝔬 n)
    (hT : T.map ιv = ((QuadFormsKB.LocalDensity.NF.Qp v Q₀).map ιv).compMat P.val)
    (L : BasedLattice 𝔬 Fv n)
    (hGram : L.gram.map ιv = P.valᵀ * ((H₀.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv) * P.val)
    {β : ℝ} (hβ : LocalDensity.HasLocalDensity (QuadFormsKB.LocalDensity.NF.π v) L.gram (IsLocalRing.ResidueField 𝔬) β) :
    (1 / 2 : ℝ) * QuadFormsKB.LocalDensity.DVR.localDensityForm T T (QuadFormsKB.LocalDensity.NF.π v) =
      (Ideal.absNorm v.asIdeal : ℝ) ^
        ((IsDiscreteValuationRing.addVal 𝔬 (2 : 𝔬)).toNat * (n * (n - 1) / 2)) * β := by
  rw [localized_form_eq v Q₀ H₀ hQ₀ P T hT L hGram]
  simpa only [QuadFormsKB.LocalDensity.DVR.siegelDensity, ite_true, eq_self, QuadFormsKB.LocalDensity.NF.q_completion] using
    siegelDensity_eq_gram L (QuadFormsKB.LocalDensity.NF.π v) (QuadFormsKB.LocalDensity.NF.irreducible_π v) hβ

/-- Determinant of that same local Gram before applying the place norm. -/
theorem localized_gram_det (H₀ : Matrix (Fin n) (Fin n) (𝓞 F))
    (P : GL (Fin n) Fv) (L : BasedLattice 𝔬 Fv n)
    (hGram : L.gram.map ιv = P.valᵀ * ((H₀.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv) * P.val) :
    (L.gram.map ιv).det = P.val.det ^ 2 * ((H₀.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv).det := by
  rw [hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

end LocalDensityMass.MassFormula
