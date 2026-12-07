import LocalDensityMass.Manuscript.Section06.VolumeExponent
import LocalDensityMass.Foundations.LocalFields.AdicRealization

/-! Specialize the physical weighted-gap minimum formula to every
finite extension of Q_2, with the spectral-norm integer and residue rings. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.FiniteExtension
universe u
local instance weightedGapMinimum_factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance weightedGapMinimum_charZero : CharZero F := charZero F
local instance weightedGapMinimum_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance weightedGapMinimum_ultrametric : IsUltrametricDist F := ultrametric F
local instance weightedGapMinimum_proper : ProperSpace F := proper F
local instance weightedGapMinimum_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance weightedGapMinimum_residueFintype : Fintype (Residue F) := residueFintype F
local instance weightedGapMinimum_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance weightedGapMinimum_adicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F
variable {n : ℕ} (L : BasedLattice (Integers F) F n)

/-- The lattice-index exponent over every finite extension of ℚ₂ is the sum of weighted
block and gap contributions, with gap exponents given by the fundamental ideals. -/
theorem physicalN_weighted_gap_minimum :
    let D := base F
    ∃ f : (ℕ × ℕ) → ℕ,
      (∀ g ∈ L.jordanGaps D,
        L.fundamentalGapValue D g.1 g.2 = ((f g : ℤ) : WithTop ℤ)) ∧
      L.physicalLatticeExponent D =
        (∑ s ∈ L.jordanScales D,
          ((s : ℤ) * ((L.jordanRank D s * (L.jordanRank D s + 1) / 2 : ℕ) : ℤ) +
          (D.ramificationIndex : ℤ) + ((L.jordanRank D s : ℤ) - 1) *
            ((((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s +
              L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s) / 2 : ℕ) : ℤ) -
              (s : ℤ)))) +
        (∑ s ∈ L.jordanScales D, ∑ k ∈ L.jordanScales D,
          if s < k then (s : ℤ) * (L.jordanRank D s : ℤ) * (L.jordanRank D k : ℤ) else 0) -
        ∑ g ∈ L.jordanGaps D, ((D.ramificationIndex - f g / 2 : ℕ) : ℤ) := by
  exact L.physicalLatticeExponent_weighted_gap_minimum (base F)
end LocalDensityMass.FiniteExtension
