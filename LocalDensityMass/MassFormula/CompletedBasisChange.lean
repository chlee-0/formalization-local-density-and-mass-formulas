import QuadFormsKB.Lattices.FreeBridge

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB.Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv

/-- Two matrices giving the same completed lattice differ on the right
by an integral invertible matrix. -/
theorem exists_completed_changeOfBasis (P P' : GL (Fin n) Fv)
    (h : locAct v P (std v) = locAct v P' (std v)) :
    ∃ U : GL (Fin n) 𝔬, P' = P * GeneralLinearGroup.map ιv U := by
  have hstd : locAct v (P⁻¹ * P') (std v) = std v := by
    rw [locAct_mul, ← h, locAct_inv_locAct]
  obtain ⟨U, hU⟩ := exists_gl_o_of_locAct_eq v hstd
  exact ⟨U, by rw [hU, ← mul_assoc, mul_inv_cancel, one_mul]⟩

/-- The bilinear Gram matrices on two bases of the same completed
lattice differ by integral congruence. -/
theorem exists_completed_gram_changeOfBasis
    (H : Matrix (Fin n) (Fin n) Fv) (P P' : GL (Fin n) Fv)
    (h : locAct v P (std v) = locAct v P' (std v))
    (B B' : Matrix (Fin n) (Fin n) 𝔬)
    (hG : B.map ιv = P.valᵀ * H * P.val)
    (hG' : B'.map ιv = P'.valᵀ * H * P'.val) :
    ∃ U : GL (Fin n) 𝔬, U.valᵀ * B * U.val = B' := by
  obtain ⟨U, hU⟩ := exists_completed_changeOfBasis v P P' h
  have hMap : (U.valᵀ * B * U.val).map ιv = B'.map ιv := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hG, hG', hU, Units.val_mul]
    change (U.val.map ιv)ᵀ * (P.valᵀ * H * P.val) * U.val.map ιv =
      (P.val * U.val.map ιv)ᵀ * H * (P.val * U.val.map ιv)
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨U, ?_⟩
  ext i j : 1
  exact IsFractionRing.injective 𝔬 Fv
    (congrArg (fun N : Matrix (Fin n) (Fin n) Fv => N i j) hMap)

end LocalDensityMass.MassFormula
