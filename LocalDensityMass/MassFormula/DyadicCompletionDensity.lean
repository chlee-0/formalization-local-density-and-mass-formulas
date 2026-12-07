import LocalDensityMass.MassFormula.LocalDensityTransport
import LocalDensityMass.MassFormula.CompletionIntegers
import LocalDensityMass.MassFormula.LatticeLocalDensity
import LocalDensityMass.Manuscript.Section08.ClosedDensityFormula

noncomputable section

open NumberField IsDedekindDomain

namespace LocalDensityMass

open FiniteExtension
open scoped BigOperators Classical

local instance dyadicCompletionPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {F : Type} [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))

/-- Identification of a dyadic completion with a finite extension of the
dyadic field: the algebra structure, its finite degree, and continuity
of the scalar embedding. -/
structure DyadicCompletion where
  algebra : Algebra ℚ_[2] (v.adicCompletion F)
  finiteDimensional : letI := algebra; FiniteDimensional ℚ_[2] (v.adicCompletion F)
  continuous_algebraMap : letI := algebra;
    Continuous (algebraMap ℚ_[2] (v.adicCompletion F))

namespace DyadicCompletion

variable (H : DyadicCompletion v)

/-- The spectral-norm integer subring is the adic integer subring of the
same completed field. -/
theorem integers_eq :
    letI := H.algebra
    letI := H.finiteDimensional
    Integers (v.adicCompletion F) = (v.adicCompletionIntegers F).toSubring := by
  letI := H.algebra
  letI := H.finiteDimensional
  exact FiniteExtension.integers_eq_adicCompletionIntegers F v H.continuous_algebraMap

/-- The integer-ring identification acts as the identity on the common
fraction field. -/
def integerRingEquiv :
    letI := H.algebra
    letI := H.finiteDimensional
    v.adicCompletionIntegers F ≃+* Integers (v.adicCompletion F) := by
  letI := H.algebra
  letI := H.finiteDimensional
  exact RingEquiv.subringCongr (H.integers_eq v).symm

theorem integerRingEquiv_commutes :
    letI := H.algebra
    letI := H.finiteDimensional
    ∀ a : v.adicCompletionIntegers F,
      algebraMap (Integers (v.adicCompletion F)) (v.adicCompletion F)
        (H.integerRingEquiv v a) =
      algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) a := by
  letI := H.algebra
  letI := H.finiteDimensional
  intro a
  exact RingEquiv.coe_subringCongr_apply (H.integers_eq v).symm a

end DyadicCompletion

namespace QuadraticLattice

open QuadFormsKB.LocalDensity

variable {n : ℕ} (M : QuadraticLattice F n) (H : DyadicCompletion v)

local notation "K" => v.adicCompletion F

/-- The completed Gram, regarded as a lattice over the integers of a finite
extension of the dyadic field. -/
def padicCompletionGram :
    letI := H.algebra
    letI := H.finiteDimensional
    BasedLattice (Integers K) K n := by
  letI := H.algebra
  letI := H.finiteDimensional
  exact (M.completionGram v).mapRingEquiv (H.integerRingEquiv v)
    (RingEquiv.refl K) (H.integerRingEquiv_commutes v)

/-- The closed dyadic coefficient of Theorem 8.1, evaluated at the transported
Gram and the uniformizer of the finite extension. -/
def dyadicEulerValue : ℝ := by
  letI := H.algebra
  letI := H.finiteDimensional
  letI completionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
  letI completionResidueFintype : Fintype (Residue K) := residueFintype K
  letI completionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
  have htwo : ¬ IsUnit (2 : Integers K) := by
    intro hu
    have hz : (IsLocalRing.residue (Integers K)) (2 : Integers K) = 0 := by
      rw [map_ofNat]
      exact CharP.cast_eq_zero (Residue K) 2
    exact (hu.map (IsLocalRing.residue (Integers K))).ne_zero hz
  exact LocalDensity.finitePlaceDyadicEulerValue (M.padicCompletionGram v H)
    (base K).uniformizer (base K).uniformizer_irreducible htwo

/-- Cho–Lee–Lee, Theorem 8.1, on the transported completed lattice,
using the relative volume comparison. -/
theorem hasLocalDensity_dyadicEulerValue :
    letI := H.algebra
    letI := H.finiteDimensional
    letI completionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
    letI completionResidueFintype : Fintype (Residue K) := residueFintype K
    letI completionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
    LocalDensity.HasLocalDensity (base K).uniformizer (M.padicCompletionGram v H).gram
      (Residue K) (M.dyadicEulerValue v H) := by
  letI := H.algebra
  letI := H.finiteDimensional
  letI completionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
  letI completionResidueFintype : Fintype (Residue K) := residueFintype K
  letI completionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
  exact (LocalDensity.Dyadic.hasLocalDensity_iff (base K) (M.padicCompletionGram v H) _).mpr
    (Manuscript.Section08.hasLocalDensity_dyadic_closedFormula K
      (M.padicCompletionGram v H))

/-- The local density entering the mass formula equals the closed dyadic
formula of the completed lattice. Both densities are limits of the same
half-normalized Gram counts. -/
theorem localDensity_eq_dyadicEulerValue :
    M.localDensity v = M.dyadicEulerValue v H := by
  letI := H.algebra
  letI := H.finiteDimensional
  letI completionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
  letI completionResidueFintype : Fintype (Residue K) := residueFintype K
  letI completionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
  have hd : LocalDensity.HasLocalDensity (NF.π v) (M.completionGram v).gram
      (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) (M.localDensity v) :=
    LocalDensity.hasLocalDensity_finitePlaceDensity (M.completionGram v)
      (NF.π v) (NF.irreducible_π v)
  have ht : LocalDensity.HasLocalDensity (base K).uniformizer (M.padicCompletionGram v H).gram
      (Residue K) (M.localDensity v) :=
    ((M.completionGram v).hasLocalDensity_iff_of_ringEquiv
      (H.integerRingEquiv v) (RingEquiv.refl K) (H.integerRingEquiv_commutes v)
      (NF.π v) (base K).uniformizer (NF.irreducible_π v)
      (base K).uniformizer_irreducible _).mp hd
  exact LocalDensity.HasLocalDensity.unique ht (M.hasLocalDensity_dyadicEulerValue v H)

/-- The closed formula of Theorem 8.1 for the local factor in the mass
formula, with the component exponent and each split sign displayed. -/
theorem localDensity_eq_dyadicProduct :
    letI := H.algebra
    letI := H.finiteDimensional
    letI completionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
    letI completionResidueFintype : Fintype (Residue K) := residueFintype K
    letI completionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
    let D := base K
    let L := M.padicCompletionGram v H
    M.localDensity v =
      (2 : ℝ) ^ ((((L.oddResidualIndices D).card -
        ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
          D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 : ℕ) : ℤ) +
        (L.evenResidualCount D : ℤ) - 1) *
      (Nat.card (Residue K) : ℝ) ^ (L.physicalLatticeExponent D) *
      (∏ i ∈ L.evenResidualIndices D,
        (1 - (L.densityResidualSplitSign D i : ℝ) *
          (Nat.card (Residue K) : ℝ) ^ (-((L.residualDimension D i / 2 : ℕ) : ℤ))) *
        (pFactor (Nat.card (Residue K)) (L.residualDimension D i / 2 - 1) : ℝ)) *
      ∏ i ∈ L.oddResidualIndices D,
        (pFactor (Nat.card (Residue K)) (L.residualDimension D i / 2) : ℝ) :=
  M.localDensity_eq_dyadicEulerValue v H

end QuadraticLattice
end LocalDensityMass
