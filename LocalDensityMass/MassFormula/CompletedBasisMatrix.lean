import QuadFormsKB.Lattices.ClassSet
import Mathlib.Algebra.Module.Lattice
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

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

/-- Any integral basis of the completed lattice extends to a basis of
the ambient vector space, hence has an invertible column matrix. -/
def completedBasisMatrix (M : Lat F n)
    (b : Module.Basis (Fin n) 𝔬 (loc v M.1)) : GL (Fin n) Fv := by
  letI : (loc v M.1).IsFullLattice Fv := loc_isLattice v M.2
  let P : Matrix (Fin n) (Fin n) Fv := Matrix.of fun i j => (b j).val i
  have hcol : P.col = b.extendOfIsFullLattice Fv := by
    funext j i
    rw [Module.Basis.extendOfIsFullLattice_apply] <;> rfl
  have hli : LinearIndependent Fv P.col := by
    rw [hcol]
    exact (b.extendOfIsFullLattice Fv).linearIndependent
  exact (Matrix.linearIndependent_col_iff_isUnit.mp hli).unit

/-- The columns are literally the given lattice basis vectors. -/
theorem completedBasisMatrix_col (M : Lat F n)
    (b : Module.Basis (Fin n) 𝔬 (loc v M.1)) (j : Fin n) :
    (completedBasisMatrix v M b).val.col j = (b j).val := by
  unfold completedBasisMatrix
  rw [IsUnit.unit_spec] <;> rfl

/-- Integral coordinate vectors in a completed basis give the corresponding
linear combination in that lattice. -/
theorem completedBasisMatrix_mulVec (M : Lat F n)
    (b : Module.Basis (Fin n) 𝔬 (loc v M.1)) (c : Fin n → 𝔬) :
    (completedBasisMatrix v M b).val *ᵥ (fun i => ιv (c i)) =
      ((∑ i, c i • b i : loc v M.1) : Fin n → Fv) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul, smul_apply_coe]
  apply Finset.sum_congr rfl
  intro i _
  have hi := congrFun (completedBasisMatrix_col v M b i) j
  change (completedBasisMatrix v M b).val j i = (b i).val j at hi
  rw [hi]
  change (b i).val j * ιv (c i) = ιv (c i) * (b i).val j
  exact mul_comm _ _

end LocalDensityMass.MassFormula
