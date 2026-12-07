import QuadFormsKB.Analysis.TraceLocalGlobal
import QuadFormsKB.Literature.HasseNorm.SquareClasses

noncomputable section

open NumberField IsDedekindDomain
open QuadFormsKB.Analysis (resChar)

namespace LocalDensityMass.MassFormula

local instance placeResiduePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

/-- A finite place lies over two precisely when two is a nonunit of its
completed integer ring. -/
theorem resChar_eq_two_iff_not_isUnit_two :
    resChar v = 2 ↔ ¬ IsUnit (2 : v.adicCompletionIntegers F) := by
  calc
    resChar v = 2 ↔ (2 : 𝓞 F) ∈ v.asIdeal :=
      QuadFormsKB.Analysis.resChar_eq_iff v 2
    _ ↔ algebraMap (𝓞 F) (v.adicCompletionIntegers F) (2 : 𝓞 F) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
      rw [QuadFormsKB.HN.mem_maximalIdeal_iff, QuadFormsKB.HN.valued_algebraMap_int,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
    _ ↔ ¬ IsUnit (2 : v.adicCompletionIntegers F) := by
      rw [map_ofNat, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- Two is a unit at every finite place of odd residue characteristic. -/
theorem isUnit_two_of_resChar_ne_two (hv : resChar v ≠ 2) :
    IsUnit (2 : v.adicCompletionIntegers F) := by
  by_contra hn
  exact hv ((resChar_eq_two_iff_not_isUnit_two v).mpr hn)

end LocalDensityMass.MassFormula
