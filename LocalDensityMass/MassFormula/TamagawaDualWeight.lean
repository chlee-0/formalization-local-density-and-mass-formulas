import LocalDensityMass.MassFormula.FiniteDeterminantProduct
import LocalDensityMass.MassFormula.RealDualWeight
import QuadFormsKB.Tamagawa.LatticeLocalGenNF

/-! The determinant cancellation for the Tamagawa volume. -/

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.Lattices (Lat loc locAct std)
open QuadFormsKB.LocalDensity
open QuadFormsKB.OMeara (dual)
open QuadFormsKB.Tamagawa (archVolSO detGram)
open QuadFormsKB.Tamagawa.LatChange (tamagawaKLat tamagawaKLat_eq_local_gen)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Invertible (2 : F)] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

/-- Express the real factor and the determinant powers of the local
bases using the half-polar dual index of the same lattice. -/
theorem tamagawaKLat_eq_dual_weight
    (hn0 : n ≠ 0) (hn2 : n ≠ 2)
    (Q₀ : QuadForm (𝓞 F) n) (hQnd : Q₀.Nondegenerate)
    (H₀ : Matrix (Fin n) (Fin n) (𝓞 F))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • H₀)
    (hH : IsUnit (H₀.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n) (B : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hM : M.1 = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i})
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (H₀.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (P : ∀ v : Places, GL (Fin n) (Fv v))
    (T : ∀ v : Places, QuadForm (𝔬 v) n)
    (hT : ∀ v : Places, (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val)
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v)) :
    tamagawaKLat Q₀ M = |(discr F : ℝ)| ^ (-((n : ℝ) * (n - 1) / 4)) *
      (((((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹ * archimedeanGammaFactor n) ^
        Fintype.card (F →ₐ[ℚ] ℂ)) *
      (M.1.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
        (-((n : ℝ) + 1) / 2)) *
      ∏' v : Places, (1 / 2 : ℝ) * DVR.localDensityForm (T v) (T v) (NF.π v) := by
  rw [tamagawaKLat_eq_local_gen hn0 hn2 Q₀ hQnd M P T hT hP,
    tprod_localDensityForm_mul_norm_det_eq hn0 hn2 Q₀ hQnd M P T hT hP B a hM,
    ← prod_archVolSO_mul_invCovol_pow Q₀ H₀ hQ₀ hH M.1 B a hM hInt]
  ring

end LocalDensityMass.MassFormula
