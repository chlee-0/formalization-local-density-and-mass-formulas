import LocalDensityMass.Foundations.GroupSchemes.BaseRealization
import LocalDensityMass.LocalDensity.Dyadic.Density
import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula
import LocalDensityMass.Manuscript.Section06.PhysicalLatticeLength
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.WholeRhoFibre

/-! The odd and dyadic density values on a finite-place Gram. -/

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

/-- The residue field at a place where two is a nonunit has characteristic two. -/
theorem residue_charTwo (htwo : ¬ IsUnit (2 : A)) : CharP κ 2 := by
  have hz : (2 : κ) = 0 := by
    simpa only [map_ofNat] using (IsLocalRing.residue_eq_zero_iff (2 : A)).mpr htwo
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa only [Nat.cast_ofNat] using hz)

/-- The dyadic base of the finite-place dispatcher with its uniformizer and residue map. -/
def dyadicBaseAt (htwo : ¬ IsUnit (2 : A)) :
    let _ : CharP κ 2 := residue_charTwo htwo
    DyadicBase A κ :=
  letI := residue_charTwo htwo
  DyadicBase.ofReduction π hπ (IsLocalRing.residue A) IsLocalRing.residue_surjective
    (IsLocalRing.ker_residue.trans hπ.maximalIdeal_eq)

/-- The source Cho value using the given uniformizer and the canonical residue
map. The exponent and count are those of the whole Cho fibre. -/
def finitePlaceDyadicValue (htwo : ¬ IsUnit (2 : A)) : ℝ :=
  letI := residue_charTwo htwo
  let D := dyadicBaseAt π hπ htwo
  letI : Algebra A κ := D.reduction.toAlgebra
  (1 / 2 : ℝ) * (Nat.card κ : ℝ) ^
    (L.physicalLatticeExponent D - (orthogonalDimension n : ℤ)) *
    (Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) : ℝ)

/-- The integral Gram density at a finite place. The unit test for two selects
the signed Gan–Yu Euler formula or the whole Cho residue-point formula. -/
def finitePlaceDensity : ℝ := by
  classical
  exact if htwo : IsUnit (2 : A) then
    (Odd.exists_hasLocalDensity_eq_ganYu L π hπ htwo).choose.ganYuDensity
  else finitePlaceDyadicValue L π hπ htwo

/-- Any Jordan basis on the supplied Gram gives the same odd-branch value. -/
theorem finitePlaceDensity_eq_ganYu (htwo : IsUnit (2 : A)) (J : Odd.JordanBasis L π) :
    finitePlaceDensity L π hπ = J.ganYuDensity := by
  classical
  rw [finitePlaceDensity, dite_eq_left htwo]
  exact HasLocalDensity.unique (Odd.exists_hasLocalDensity_eq_ganYu L π hπ htwo).choose_spec
    (J.hasLocalDensity_eq_euler hπ htwo)

/-- At a dyadic place the dispatcher uses the whole Cho value. -/
theorem finitePlaceDensity_eq_dyadicValue (htwo : ¬ IsUnit (2 : A)) :
    finitePlaceDensity L π hπ = finitePlaceDyadicValue L π hπ htwo := by
  classical
  rw [finitePlaceDensity, dite_eq_right htwo]

end DVR

end LocalDensity
