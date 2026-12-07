import QuadFormsKB.Tamagawa.OrbitalEuler

/-! The normalized determinant norm on the local bases used by the Tamagawa product. -/

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB.Lattices (loc locAct locAct_mul locAct_inv_locAct std)
open QuadFormsKB.Tamagawa (exists_GL_o_of_locAct_std norm_coe_unit)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- Any two completion bases for the same local lattice have the same determinant norm. -/
theorem norm_det_eq_of_locAct_std_eq
    (P Q : GL (Fin n) Fv)
    (h : locAct v P (std v) = locAct v Q (std v)) :
    ‖P.val.det‖ = ‖Q.val.det‖ := by
  have hstd : locAct v (P⁻¹ * Q) (std v) = std v := by
    rw [locAct_mul, ← h, locAct_inv_locAct]
  obtain ⟨U, hU⟩ := exists_GL_o_of_locAct_std v _ hstd
  have hMatrix : U.val.map (algebraMap 𝔬 Fv) = (P⁻¹ * Q).val :=
    congrArg Units.val hU
  have hChange : ((U.val.det : 𝔬) : Fv) = (P⁻¹ * Q).val.det := by
    change algebraMap 𝔬 Fv U.val.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hMatrix]
  have hDet : Q.val.det = P.val.det * ((U.val.det : 𝔬) : Fv) := by
    rw [hChange, ← det_mul, ← Units.val_mul, mul_inv_cancel_left]
  have hNorm : ‖((U.val.det : 𝔬) : Fv)‖ = 1 :=
    norm_coe_unit v (U.isUnit.map Matrix.detMonoidHom)
  rw [hDet, norm_mul, hNorm, mul_one]

/-- A completion basis has the determinant norm of any global
basis giving the same localization. -/
theorem norm_det_eq_on_localized_basis
    (L : Submodule (𝓞 F) (Fin n → F))
    (A : GL (Fin n) F) (P : GL (Fin n) Fv)
    (hA : loc v (QuadFormsKB.Lattices.latOf A) = loc v L)
    (hP : loc v L = locAct v P (std v)) :
    ‖P.val.det‖ = ‖algebraMap F Fv A.val.det‖ := by
  let g := Matrix.GeneralLinearGroup.map (algebraMap F Fv) A
  have hg : locAct v g (std v) = loc v L := by
    rw [QuadFormsKB.Lattices.latOf, QuadFormsKB.Lattices.loc_glImage,
      QuadFormsKB.Lattices.loc_intVec] at hA
    exact hA
  have hdet : algebraMap F Fv A.val.det = g.val.det := by
    rw [RingHom.map_det]
    rfl
  rw [hdet]
  exact norm_det_eq_of_locAct_std_eq v P g (hP.symm.trans hg.symm)

end LocalDensityMass.MassFormula
