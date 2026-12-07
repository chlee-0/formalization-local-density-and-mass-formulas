import LocalDensityMass.MassFormula.NormalizedTamagawaVolume
import LocalDensityMass.MassFormula.GanYuArchimedeanDegrees

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.HilbertModular (formF)
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.Lattices (IsIntegral IsTotallyPosDef Lat loc locAct mass std)
open QuadFormsKB.LocalDensity
open QuadFormsKB.OMeara (dual)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

private theorem ganyu_degree_ratio_eq_gamma (hn : 3 ≤ n) :
    (if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2)) =
      archimedeanGammaFactor n := by
  split
  · rename_i h
    rw [ganYuEvenDegreeRatio_eq_archimedeanGammaFactor,
      show 2 * (n / 2 - 1 + 1) = n by omega]
  · rename_i h
    rw [ganYuOddDegreeRatio_eq_archimedeanGammaFactor,
      show 2 * (n / 2) + 1 = n by omega]

/-- Bilinear integrality on the given lattice implies integrality for the
same Hanke form with Hessian twice the Gram. -/
theorem isIntegral_of_bilinear_integral
    (L₀ : BasedLattice (𝓞 F) F n) (Q₀ : QuadForm (𝓞 F) n)
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram) (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) :
    IsIntegral (formF Q₀) M.1 := by
  letI : Invertible (2 : F) := invertibleOfNonzero (by norm_num)
  have hQF : (formF Q₀).hessian = (2 : F) • L₀.gram.map (algebraMap (𝓞 F) F) := by
    change (Q₀.map (algebraMap (𝓞 F) F)).hessian = _
    rw [QuadForm.hessian_map, hQ₀]
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  show IsIntegral (formF Q₀) M.1
  intro x hx
  have hdiag := bilinear_eq_gram (formF Q₀)
    (L₀.gram.map (algebraMap (𝓞 F) F)) hQF x x
  rw [QuadFormsKB.OMeara.bil_self, QuadForm.toQuadraticForm_apply] at hdiag
  change (formF Q₀).eval x ∈ (algebraMap (𝓞 F) F).range
  rw [hdiag]
  exact Submodule.mem_one.mp (hInt x hx x hx)

/-- The mass of the totally definite lattice in the bilinear-density
normalization. The local factors refer to the same completion basis matrices. The mass
identity is the explicit input supplied by the totally real theorem. -/
theorem exists_mass_ganyu_of_mass_formula
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hpd : IsTotallyPosDef (formF Q₀))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n)
    (B : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hM : M.1 = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i})
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (P : ∀ v : Places, GL (Fin n) (Fv v))
    (T : ∀ v : Places, QuadForm (𝔬 v) n)
    (hT : ∀ v : Places, (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val)
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v))
    (hMass : mass (formF Q₀) M = (QuadFormsKB.Tamagawa.LatChange.tamagawaKLat Q₀ M)⁻¹) :
    ∃ L : ∀ v : Places, BasedLattice (𝔬 v) (Fv v) n,
      (∀ v : Places,
        (L v).gram.map (ιv v) =
          (P v).valᵀ * ((L₀.gram.map (NF.ι v)).map (ιv v)) * (P v).val ∧
        T v = DVR.dvr_ofMatrix (L v).gram) ∧
      mass (formF Q₀) M = |(discr F : ℝ)| ^ (((n : ℝ) * (n - 1) / 4)) *
        ((if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2))⁻¹) ^
          Module.finrank ℚ F *
        (M.1.toAddSubgroup.relIndex
          (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
          (((n : ℝ) + 1) / 2) *
        (∏' v : Places, LocalDensity.finitePlaceDensity (L v) (NF.π v) (NF.irreducible_π v))⁻¹ := by
  letI : Invertible (2 : F) := invertibleOfNonzero (by norm_num)
  have hQnd : Q₀.Nondegenerate := QuadFormsKB.Tamagawa.nondegenerate_of_map hpd.nondegenerate
  obtain ⟨L, hLocal, hVolume⟩ :=
    exists_tamagawa_normalized_volume (by omega) (by omega) L₀ Q₀ hQnd hQ₀ hH
      M B a hM hInt P T hT hP
  refine ⟨L, hLocal, ?_⟩
  have hIndexNonneg : 0 ≤
      (M.1.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) :=
    Nat.cast_nonneg _
  have hexponent : (-((n : ℝ) + 1) / 2) = -(((n : ℝ) + 1) / 2) := by ring
  rw [hMass, hVolume, ganyu_degree_ratio_eq_gamma hn, AlgHom.card, hexponent,
    Real.rpow_neg (abs_nonneg _), Real.rpow_neg hIndexNonneg]
  simp only [_root_.mul_inv_rev, inv_inv, inv_pow]
  ring

end LocalDensityMass.MassFormula
