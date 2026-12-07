import LocalDensityMass.MassFormula.TamagawaDualWeight
import LocalDensityMass.MassFormula.LocalizedDensity
import LocalDensityMass.MassFormula.RamificationWeight

/-! Cancellation of the local coefficient corrections against the real power of two. -/

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.Lattices (Lat loc locAct std)
open QuadFormsKB.LocalDensity
open QuadFormsKB.OMeara (dual)
open QuadFormsKB.Tamagawa.LatChange (tamagawaKLat)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Invertible (2 : F)] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

/-- On the local bases, the coefficient comparison and real
normalization give the Tamagawa measure in bilinear-density normalization. -/
theorem exists_tamagawa_normalized_volume
    (hn0 : n ≠ 0) (hn2 : n ≠ 2)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hQnd : Q₀.Nondegenerate)
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n) (B : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hM : M.1 = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i})
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (P : ∀ v : Places, GL (Fin n) (Fv v))
    (T : ∀ v : Places, QuadForm (𝔬 v) n)
    (hT : ∀ v : Places, (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val)
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v)) :
    ∃ L : ∀ v : Places, BasedLattice (𝔬 v) (Fv v) n,
      (∀ v : Places,
        (L v).gram.map (ιv v) =
          (P v).valᵀ * ((L₀.gram.map (NF.ι v)).map (ιv v)) * (P v).val ∧
        T v = DVR.dvr_ofMatrix (L v).gram) ∧
      tamagawaKLat Q₀ M = |(discr F : ℝ)| ^ (-((n : ℝ) * (n - 1) / 4)) *
        (archimedeanGammaFactor n) ^ Fintype.card (F →ₐ[ℚ] ℂ) *
        (M.1.toAddSubgroup.relIndex
          (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
          (-((n : ℝ) + 1) / 2) *
        ∏' v : Places, LocalDensity.finitePlaceDensity (L v) (NF.π v) (NF.irreducible_π v) := by
  classical
  have hIntegral : ∀ x ∈ M.1, ∀ y ∈ M.1, ∃ z : 𝓞 F,
      algebraMap (𝓞 F) F z = (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y :=
    fun x hx y hy => Submodule.mem_one.mp (hInt x hx y hy)
  choose L hGram hForm hFactor using fun v : Places =>
    exists_localized_density v L₀ M.1 hIntegral Q₀ hQ₀ (P v) (hP v) (T v) (hT v)
  refine ⟨L, fun v => ⟨hGram v, hForm v⟩, ?_⟩
  let d : ℕ := n * (n - 1) / 2
  let c (v : Places) : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^
    (IsDiscreteValuationRing.addVal (𝔬 v) (2 : 𝔬 v)).toNat
  let f (v : Places) : ℝ := (1 / 2 : ℝ) * DVR.localDensityForm (T v) (T v) (NF.π v)
  let g (v : Places) : ℝ := LocalDensity.finitePlaceDensity (L v) (NF.π v) (NF.irreducible_π v)
  have hfg (v : Places) : f v = c v ^ d * g v := by
    dsimp [f, c, d, g]
    rw [← pow_mul]
    exact hFactor v
  have hc0 (v : Places) : c v ≠ 0 := by
    intro h0
    have h := completion_norm_two (F := F) v
    change ‖(2 : Fv v)‖ = (c v)⁻¹ at h
    rw [h0, _root_.inv_zero] at h
    exact (norm_ne_zero_iff.mpr (by norm_num)) h
  have hCs : Function.HasFiniteMulSupport c := ramification_factor_hasFiniteMulSupport
  have hInv : Multipliable (fun v : Places => (c v ^ d)⁻¹) :=
    multipliable_of_hasFiniteMulSupport ((hCs.pow d).inv)
  have hf : Multipliable f := multipliable_localDensityForm hn0 hn2 Q₀ hQnd M P T hT hP
  have hg : Multipliable g := (hf.mul hInv).congr fun v => by
    rw [hfg v]
    field_simp [hc0 v]
  have hc : Multipliable (fun v : Places => c v ^ d) :=
    (multipliable_of_hasFiniteMulSupport hCs : Multipliable c).pow d
  have hProd : (∏' v : Places, f v) = (2 : ℝ) ^ (Module.finrank ℚ F * d) * ∏' v : Places, g v := by
    rw [tprod_congr hfg, hc.tprod_mul hg]
    rw [show (∏' v : Places, c v ^ d) = (2 : ℝ) ^ (Module.finrank ℚ F * d) by
      simp_rw [c, ← pow_mul]
      exact tprod_ramification_weight d]
  have hCancel : ((((2 : ℝ) ^ d)⁻¹ * archimedeanGammaFactor n) ^ Fintype.card (F →ₐ[ℚ] ℂ)) *
      (2 : ℝ) ^ (Module.finrank ℚ F * d) =
      (archimedeanGammaFactor n) ^ Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [mul_pow, inv_pow, ← pow_mul, AlgHom.card, Nat.mul_comm d (Module.finrank ℚ F)]
    field_simp
  rw [tamagawaKLat_eq_dual_weight hn0 hn2 Q₀ hQnd L₀.gram hQ₀ hH M B a hM hInt P T hT hP]
  change (_ : ℝ) * (((((2 : ℝ) ^ d)⁻¹ * archimedeanGammaFactor n) ^
    Fintype.card (F →ₐ[ℚ] ℂ)) * _) * (∏' v : Places, f v) = _
  rw [hProd, ← hCancel]
  ring

end LocalDensityMass.MassFormula
