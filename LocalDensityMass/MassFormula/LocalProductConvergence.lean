import LocalDensityMass.MassFormula.LocalDeterminant
import QuadFormsKB.Tamagawa.LocalOrbitalGlobal

/-! Convergence on the completion bases in the Tamagawa product. -/

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.Lattices (Lat loc locAct std loc_eventually_std locAct_one)
open QuadFormsKB.LocalDensity
open QuadFormsKB.QuadForm (map_compMat eval_compMat)
open QuadFormsKB.Tamagawa
  (exists_GL_o_of_locAct_std multipliable_siegelDensity siegelDensity_pos)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

/-- Away from the finitely many nonstandard localizations, the local
basis has unit determinant and gives an integral change of variables in the density. -/
theorem siegelDensity_eq_on_standard_localization
    (v : Places) (Q₀ : QuadForm (𝓞 F) n) (P : GL (Fin n) (Fv v))
    (T : QuadForm (𝔬 v) n)
    (hT : T.map (ιv v) = ((NF.Qp v Q₀).map (ιv v)).compMat P.val)
    (hStd : locAct v P (std v) = std v) :
    (1 / 2 : ℝ) * DVR.localDensityForm T T (NF.π v) = NF.siegelDensity v Q₀ Q₀ := by
  obtain ⟨U, hU⟩ := exists_GL_o_of_locAct_std v P hStd
  have hMap : U.val.map (ιv v) = P.val := congrArg Units.val hU
  have hForm : T = (NF.Qp v Q₀).compMat U.val := by
    apply NF.map_injective (IsFractionRing.injective (𝔬 v) (Fv v))
    rw [hT, ← map_compMat, hMap]
  have hIso : QuadFormsKB.Siegel.IsometricGL (NF.Qp v Q₀) T :=
    ⟨U, fun x => by rw [hForm, eval_compMat]⟩
  rw [NF.siegelDensity, if_pos rfl, NF.localDensityForm_eq_completion,
    DVR.localDensityForm_congr_left hIso, DVR.localDensityForm_congr_right _ hIso]

/-- The family of local density factors is multipliable. The
cofinite agreement uses the given local bases and the lattice. -/
theorem multipliable_localDensityForm
    (hn0 : n ≠ 0) (hn2 : n ≠ 2) (Q₀ : QuadForm (𝓞 F) n) (hQnd : Q₀.Nondegenerate)
    (M : Lat F n) (P : ∀ v : Places, GL (Fin n) (Fv v))
    (T : ∀ v : Places, QuadForm (𝔬 v) n)
    (hT : ∀ v : Places, (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val)
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v)) :
    Multipliable fun v : Places => (1 / 2 : ℝ) * DVR.localDensityForm (T v) (T v) (NF.π v) := by
  let f (v : Places) := (1 / 2 : ℝ) * DVR.localDensityForm (T v) (T v) (NF.π v)
  let g (v : Places) := NF.siegelDensity v Q₀ Q₀
  have hg (v : Places) : g v ≠ 0 := (siegelDensity_pos v Q₀ hQnd).ne'
  have hEq : ∀ᶠ v : Places in Filter.cofinite, f v = g v := by
    filter_upwards [loc_eventually_std M.2] with v hv
    exact siegelDensity_eq_on_standard_localization v Q₀ (P v) (T v)
      (hT v) ((hP v).symm.trans hv)
  have hs : Function.HasFiniteMulSupport fun v : Places => f v / g v := by
    apply (Filter.eventually_cofinite.mp hEq).subset
    intro v hv hEqV
    apply hv
    simp [hEqV, hg v]
  exact ((multipliable_siegelDensity hn0 hn2 Q₀ hQnd).mul
    (multipliable_of_hasFiniteMulSupport hs)).congr (fun v => by
      change g v * (f v / g v) = f v
      field_simp [hg v])

/-- The determinant powers of the given local bases have finite multiplicative support. -/
theorem hasFiniteMulSupport_norm_det_pow
    (M : Lat F n) (P : ∀ v : Places, GL (Fin n) (Fv v))
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v)) :
    Function.HasFiniteMulSupport fun v : Places => ‖(P v).val.det‖ ^ (n + 1) := by
  apply (Filter.eventually_cofinite.mp (loc_eventually_std M.2)).subset
  intro v hv hStd
  have hLoc : locAct v (P v) (std v) = locAct v (1 : GL (Fin n) (Fv v)) (std v) := by
    rw [locAct_one, ← hP v]
    exact hStd
  have hDet := norm_det_eq_of_locAct_std_eq v (P v) 1 hLoc
  apply hv
  simp [hDet]

end LocalDensityMass.MassFormula
