import QuadFormsKB.Tamagawa.QuatEpsteinIdealNF
import LocalDensityMass.MassFormula.SteinitzCoordinates

noncomputable section

open NumberField Matrix
open scoped Matrix nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB.Lattices
open QuadFormsKB.Lattices.Steinitz
open QuadFormsKB.IdeleClass (FracIdeal)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- Steinitz's normal form, expressed in the columns and coefficient
ideals of the covolume and dual-index formulas (O'Meara, 81:5). -/
theorem exists_pseudobasis [IsTotallyReal F] (hn : 0 < n) (M : Lat F n) :
    ∃ (B : GL (Fin n) F) (a : Fin n → FracIdeal F),
      M.1 = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i} := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨B, C, hM⟩ := exists_eq_glImage_steinitzLat M.2
    obtain ⟨I, hI⟩ := QuadFormsKB.QuatOrder.Gen.exists_fracIdeal_of_steinitz M.2 hM
    let a : Fin (m + 1) → FracIdeal F := fun i => if i = Fin.last m then I else 1
    refine ⟨B, a, ?_⟩
    rw [hM, ← hI]
    exact glImage_steinitzLat_eq_pseudobasis B I

end LocalDensityMass.MassFormula
