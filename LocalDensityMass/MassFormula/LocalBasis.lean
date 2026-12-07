import LocalDensityMass.MassFormula.CompletedBasis
import LocalDensityMass.MassFormula.CompletedBasisMatrix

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

/-- The completed lattice is the image of the standard integral
lattice under the matrix of any of its bases. -/
theorem loc_eq_completedBasisMatrix (M : Lat F n)
    (b : Module.Basis (Fin n) 𝔬 (loc v M.1)) :
    loc v M.1 = locAct v (completedBasisMatrix v M b) (std v) := by
  ext x
  rw [mem_locAct]
  constructor
  · intro hx
    let z : loc v M.1 := ⟨x, hx⟩
    let c : Fin n → 𝔬 := fun i => b.repr z i
    refine ⟨fun i => ιv (c i), ?_, ?_⟩
    · intro i
      simpa using (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (c i).2
    · rw [completedBasisMatrix_mulVec]
      exact congrArg Subtype.val (b.sum_repr z)
  · rintro ⟨y, hy, rfl⟩
    let c : Fin n → 𝔬 := fun i => toO v (y i) (by simpa using hy i)
    have hc : (fun i => ιv (c i)) = y := by rfl
    rw [← hc, completedBasisMatrix_mulVec]
    exact Subtype.property _

/-- Every completed lattice has an integral basis in the matrix form used
in the local mass product. -/
theorem exists_local_basis (M : Lat F n) :
    ∃ P : GL (Fin n) Fv, loc v M.1 = locAct v P (std v) :=
  ⟨completedBasisMatrix v M (completedLatticeBasis v M),
    loc_eq_completedBasisMatrix v M (completedLatticeBasis v M)⟩

end LocalDensityMass.MassFormula
