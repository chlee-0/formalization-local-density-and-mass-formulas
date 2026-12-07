import LocalDensityMass.Lattice.LocalLattice
import QuadFormsKB.LocalDensity.NFBridge
import QuadFormsKB.LocalDensity.FormDensity

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.LocalDensity

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv

/-- The pulled-back Hessian is twice the Gram of the completed lattice. -/
theorem local_form_hessian_eq
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (P : GL (Fin n) Fv) (L : BasedLattice 𝔬 Fv n)
    (hGram : L.gram.map ιv = P.valᵀ * ((L₀.gram.map (NF.ι v)).map ιv) * P.val) :
    ((DVR.dvr_ofMatrix L.gram).map ιv).hessian =
      (((NF.Qp v Q₀).map ιv).compMat P.val).hessian := by
  have hAmbient : ((NF.Qp v Q₀).map ιv).hessian =
      (2 : Fv) • ((L₀.gram.map (NF.ι v)).map ιv) := by
    rw [QuadForm.hessian_map, NF.Qp, QuadForm.hessian_map, hQ₀]
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have hLocal : (DVR.dvr_ofMatrix L.gram).hessian = (2 : 𝔬) • L.gram := by
    rw [DVR.dvr_hessian_ofMatrix, L.gram_symmetric.eq, two_smul]
  rw [QuadForm.hessian_map, hLocal, QuadForm.hessian_compMat, hAmbient,
    Matrix.mul_smul, Matrix.smul_mul, ← hGram]
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]

end LocalDensityMass.MassFormula
