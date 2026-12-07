import LocalDensityMass.MassFormula.DyadicCompletionDensity
import LocalDensityMass.MassFormula.PadicCompletionIntegers
import LocalDensityMass.MassFormula.PlaceResidueCharacteristic

noncomputable section

open NumberField IsDedekindDomain
open QuadFormsKB.Analysis (resChar)

namespace LocalDensityMass

open FiniteExtension
open scoped BigOperators Classical

local instance finitePlaceDyadicPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

/-- The canonical continuous finite-dimensional dyadic algebra of a
number field completion at a place above two. -/
abbrev DyadicCompletion.ofResidueCharTwo (hv : resChar v = 2) : DyadicCompletion v where
  algebra := MassFormula.completionPadicAlgebra v hv
  finiteDimensional := MassFormula.completion_finiteDimensional v hv
  continuous_algebraMap := MassFormula.continuous_completion_algebraMap v hv

namespace QuadraticLattice

variable {n : ℕ} (M : QuadraticLattice F n)

local notation "K" => v.adicCompletion F

/-- The local factor in the mass formula at a place above two equals the
closed density of Theorem 8.1, evaluated on its completed lattice. -/
theorem localDensity_eq_dyadicEulerValue_of_resChar_eq_two (hv : resChar v = 2) :
    M.localDensity v =
      M.dyadicEulerValue v (DyadicCompletion.ofResidueCharTwo v hv) :=
  M.localDensity_eq_dyadicEulerValue v (DyadicCompletion.ofResidueCharTwo v hv)

/-- The density of the transported completed Gram is the closed dyadic
formula, with respect to its spectral-norm uniformizer. -/
theorem hasLocalDensity_dyadicEulerValue_of_resChar_eq_two (hv : resChar v = 2) :
    letI := MassFormula.completionPadicAlgebra v hv
    letI := MassFormula.completion_finiteDimensional v hv
    letI completionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
    letI completionResidueFintype : Fintype (Residue K) := residueFintype K
    letI completionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
    LocalDensity.HasLocalDensity (base K).uniformizer
      (M.padicCompletionGram v (DyadicCompletion.ofResidueCharTwo v hv)).gram
      (Residue K) (M.dyadicEulerValue v (DyadicCompletion.ofResidueCharTwo v hv)) :=
  M.hasLocalDensity_dyadicEulerValue v (DyadicCompletion.ofResidueCharTwo v hv)

/-- Theorem 8.1 for the local factor in the mass formula at every finite
place above two, using the actual completed quadratic lattice and the
canonical algebra over the dyadic field. -/
theorem localDensity_eq_dyadicProduct_of_resChar_eq_two (hv : resChar v = 2) :
    letI := MassFormula.completionPadicAlgebra v hv
    letI := MassFormula.completion_finiteDimensional v hv
    letI completionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
    letI completionResidueFintype : Fintype (Residue K) := residueFintype K
    letI completionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
    let D := base K
    let L := M.padicCompletionGram v (DyadicCompletion.ofResidueCharTwo v hv)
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
  M.localDensity_eq_dyadicProduct v (DyadicCompletion.ofResidueCharTwo v hv)

end QuadraticLattice
end LocalDensityMass
