import LocalDensityMass.MassFormula.LocalHessian
import QuadFormsKB.LocalDensity.FormDensitySelf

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

/-- The quadratic form on the integral Gram of a completed lattice is
the pullback of the quadratic form. The Hessian is twice the
bilinear Gram, including at places above two. -/
theorem local_form_map_eq
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (P : GL (Fin n) Fv) (L : BasedLattice 𝔬 Fv n)
    (hGram : L.gram.map ιv = P.valᵀ * ((L₀.gram.map (NF.ι v)).map ιv) * P.val) :
    (DVR.dvr_ofMatrix L.gram).map ιv =
      ((NF.Qp v Q₀).map ιv).compMat P.val := by
  have h := local_form_hessian_eq v L₀ Q₀ hQ₀ P L hGram
  apply QuadForm.eq_of_eval_eq
  intro x
  apply mul_left_cancel₀ (two_ne_zero : (2 : Fv) ≠ 0)
  calc
    2 * ((DVR.dvr_ofMatrix L.gram).map ιv).eval x =
        x ⬝ᵥ (((DVR.dvr_ofMatrix L.gram).map ιv).hessian *ᵥ x) :=
      (QuadForm.dotProduct_hessian_self _ _).symm
    _ = _ := by rw [h, QuadForm.dotProduct_hessian_self]

end LocalDensityMass.MassFormula
