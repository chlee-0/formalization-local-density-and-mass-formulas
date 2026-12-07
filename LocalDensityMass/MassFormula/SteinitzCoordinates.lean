import QuadFormsKB.Lattices.Steinitz
import QuadFormsKB.Tamagawa.IdeleClass
import QuadFormsKB.Literature.OMeara.Sec82DualAdapted

noncomputable section

open NumberField Matrix
open scoped Matrix nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB.Lattices
open QuadFormsKB.Lattices.Steinitz
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.OMeara (mem_iSup_smul_span_iff_exists)

variable {F : Type} [Field F] [NumberField F] {m : ℕ}

/-- The normal form of Steinitz is the pseudo-basis whose coefficients
are the unit ideal in the first coordinates and the given ideal in the
last coordinate. -/
theorem mem_steinitzLat_iff_ideal_coordinates
    (I : FracIdeal F) (x : Fin (m + 1) → F) :
    x ∈ steinitzLat (m := m) (I.val : Submodule (𝓞 F) F) ↔
      ∀ i : Fin (m + 1), x i ∈
        (((if i = Fin.last m then I else 1 : FracIdeal F)).val : Submodule (𝓞 F) F) := by
  change ((∀ i : Fin m, x i.castSucc ∈ (algebraMap (𝓞 F) F).range) ∧
    x (Fin.last m) ∈ (I.val : Submodule (𝓞 F) F)) ↔ _
  rw [Fin.forall_fin_succ']
  simp only [Fin.castSucc_ne_last, if_false, eq_self, if_true, Units.val_one,
    FractionalIdeal.coe_one, Submodule.mem_one] <;> rfl

/-- The image of the Steinitz lattice has the corresponding ideal multiples
of the columns of its ambient basis. -/
theorem glImage_steinitzLat_eq_pseudobasis
    (B : GL (Fin (m + 1)) F) (I : FracIdeal F) :
    glImage B (steinitzLat (m := m) (I.val : Submodule (𝓞 F) F)) =
      ⨆ i, (((if i = Fin.last m then I else 1 : FracIdeal F)).val :
        Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i} := by
  classical
  ext x
  rw [mem_glImage, mem_iSup_smul_span_iff_exists]
  simp only [mem_steinitzLat_iff_ideal_coordinates]
  have hmul (y : Fin (m + 1) → F) : B.val *ᵥ y = ∑ i, y i • B.val.col i := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, hmul y⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, hmul y⟩

end LocalDensityMass.MassFormula
