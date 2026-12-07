import LocalDensityMass.LocalDensity.Dyadic.FinitePlaceDensityValue
import LocalDensityMass.Foundations.LocalFields.AdicRealization
import LocalDensityMass.LocalDensity.Dyadic.CongruenceCount
import LocalDensityMass.LocalDensity.Dyadic.DensityComparison

/-! The two local density formulas on the same integral Gram at a completed
finite place of characteristic zero. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity

universe u

section DVR

variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Fintype (IsLocalRing.ResidueField A)]
  {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

local notation "κ" => IsLocalRing.ResidueField A

/-- The common half-normalized all-matrix sequence on the supplied Gram
converges to the corresponding branch formula. -/
theorem hasLocalDensity_finitePlaceDensity
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] :
    HasLocalDensity π L.gram κ (finitePlaceDensity L π hπ) := by
  classical
  by_cases htwo : IsUnit (2 : A)
  · rw [finitePlaceDensity, dite_eq_left htwo]
    exact (Odd.exists_hasLocalDensity_eq_ganYu L π hπ htwo).choose_spec
  · rw [finitePlaceDensity_eq_dyadicValue L π hπ htwo]
    let _ : CharP κ 2 := residue_charTwo htwo
    let D := dyadicBaseAt π hπ htwo
    exact (LocalDensity.Dyadic.hasLocalDensity_iff D L _).mpr
      (L.density_hasLocalDensity D)

end DVR

section DyadicExtension

open LocalDensityMass.FiniteExtension

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance : CharZero F := charZero F
local instance : NontriviallyNormedField F := normedFieldStructure F
local instance : IsUltrametricDist F := ultrametric F
local instance : ProperSpace F := proper F
local instance : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance : Fintype (Residue F) := residueFintype F
local instance : CharP (Residue F) 2 := LocalDensityMass.FiniteExtension.residue_charTwo F
local instance : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

/-- The dispatcher specializes to every finite extension of ℚ₂ with its
existing base uniformizer. -/
theorem hasLocalDensity_finitePlaceDensity_finiteExtension
    {n : ℕ} (L : BasedLattice (Integers F) F n) :
    let D := base F
    HasLocalDensity D.uniformizer L.gram (Residue F)
      (finitePlaceDensity L D.uniformizer D.uniformizer_irreducible) := by
  let D := base F
  exact hasLocalDensity_finitePlaceDensity L D.uniformizer D.uniformizer_irreducible

end DyadicExtension

end LocalDensity
