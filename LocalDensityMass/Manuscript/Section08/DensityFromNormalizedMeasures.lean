import LocalDensityMass.LocalDensity.Dyadic.RelativeFormTransition
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormPiece
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.MeasureLaws
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CanonicalResidueVolume
import LocalDensityMass.Manuscript.Section08.LocalDensityFromInvariants

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalAssemblyPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalAssemblyCharZero : CharZero K := charZero K
local instance finalAssemblyNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalAssemblyUltra : IsUltrametricDist K := ultrametric K
local instance finalAssemblyProper : ProperSpace K := proper K
local instance finalAssemblyDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalAssemblyFintype : Fintype (Residue K) := residueFintype K
local instance finalAssemblyCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalAssemblyCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalAssemblyComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "π" => DyadicBase.uniformizer D
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

local instance finalAssemblyMeas : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

variable (μM : Measure (Matrix (Fin n) (Fin n) K)) [μM.IsAddHaarMeasure]
  (μW : Measure (Fin (orthogonalDimension n) → K)) [μW.IsAddHaarMeasure]
  (μU : Measure (BasedLattice.GramUpperIndex n → K)) [μU.IsAddHaarMeasure] [SFinite μU]
  (hM : μM (gramTubeTargetLattice n (Integers K) : Set (Matrix (Fin n) (Fin n) K)) = 1)
  (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) (Integers K) :
    Set (Fin (orthogonalDimension n) → K)) = 1)
  (hU : μU (dvrCoordinateLattice (ι := BasedLattice.GramUpperIndex n) (Integers K) :
    Set (BasedLattice.GramUpperIndex n → K)) = 1)

local notation "terminal" => L.geometricDilatationStage_identityDefect D 0
local notation "cover" => relativeCover K L μM μW μU hM hW hU

set_option maxHeartbeats 800000 in
/-- The canonical comparison needs only the mass of one contained
positive-depth Cho cylinder. -/
theorem choFinal_canonicalComparison :
    CanonicalMeasureComparison L D terminal le_rfl
      (gramRelativeMeasure K L terminal le_rfl (cover).relative.1) := by
  classical
  let C₀ := cover
  let μ := gramRelativeMeasure K L terminal le_rfl C₀.relative.1
  have hFinite := gramRelativeMeasure_isFinite K L terminal le_rfl μM μW μU C₀
  have hLeft := gramRelativeMeasure_leftInvariant K L terminal le_rfl μM hM μW μU hU C₀
  obtain ⟨i, g, hr, hc, hPiece, hMaps⟩ := relativeCover_pieceGeometry K L μM μW μU hM hW hU
  obtain ⟨k, p, hMass⟩ := choFinal_mass_on_piece K L terminal le_rfl μM μW μU C₀ i g
    hr hc hPiece hMaps
  obtain ⟨ν, hν, hCyl, _, _, hRes, hTotal, hUnique⟩ :=
    choCanonicalResidueVolume K L terminal le_rfl
  let scale : ℝ≥0∞ :=
    (((Nat.card (Residue K) : ℝ≥0) ^ L.physicalLatticeExponent D : ℝ≥0) : ℝ≥0∞)
  have hEq := ((hUnique μ hFinite hLeft scale).2 k p).mp
    (hMass.trans (congrArg (scale * ·) (hCyl k p).symm))
  exact ⟨ν, hν, hCyl, hRes, hTotal, hEq⟩

include hM hW hU in
open Classical in
set_option maxHeartbeats 800000 in
/-- The Gram limit and the canonical measure comparison on one and the same
relative measure give the formula in thm:local-density-invariants. -/
theorem density_hasLocalDensity_closed_formula_of_of_normalizedMeasures :
    HasLocalDensity D L
      ((2 : ℝ) ^ ((((L.oddResidualIndices D).card -
          ∑ i ∈ Finset.range (L.jordanScaleBound (base K).uniformizer (base K).uniformizer_irreducible +
            (base K).ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 : ℕ) : ℤ) +
          (L.evenResidualCount D : ℤ) - 1) *
        (Nat.card (Residue K) : ℝ) ^ (L.physicalLatticeExponent D) *
        (∏ i ∈ L.evenResidualIndices D,
          (1 - (L.densityResidualSplitSign D i : ℝ) *
            (Nat.card (Residue K) : ℝ) ^ (-((L.residualDimension D i / 2 : ℕ) : ℤ))) *
          (pFactor (Nat.card (Residue K)) (L.residualDimension D i / 2 - 1) : ℝ)) *
        ∏ i ∈ L.oddResidualIndices D, (pFactor (Nat.card (Residue K)) (L.residualDimension D i / 2) : ℝ)) := by
  let μCho := gramRelativeMeasure K L terminal le_rfl (cover).relative.1
  have hGram := (dyadicGramTubeRelativeMeasure_of_product K L μM hM μW μU hU
    (cover).relative.1 (cover).relative.2).2
  exact density_hasLocalDensity_closed_formula_of_measureComparison L D μCho
    (gramRelativeMeasure_hasLocalDensity K L terminal le_rfl (cover).relative.1 hGram)
    (choFinal_canonicalComparison K L μM μW μU hM hW hU)

end LocalDensityMass.Manuscript.Section08
