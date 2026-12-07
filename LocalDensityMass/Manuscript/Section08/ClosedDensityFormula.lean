import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormHaarAssembly
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormMatrixHaar
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormCoordinateHaar
import LocalDensityMass.Manuscript.Section08.DensityFromNormalizedMeasures

/-! The dyadic local density as a limit of normalized Gram congruence counts
and its expression in terms of the Jordan invariants. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalDensityPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalDensityCharZero : CharZero K := charZero K
local instance finalDensityNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalDensityUltra : IsUltrametricDist K := ultrametric K
local instance finalDensityProper : ProperSpace K := proper K
local instance finalDensityDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalDensityFintype : Fintype (Residue K) := residueFintype K
local instance finalDensityCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalDensityCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalDensityComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

open Classical in
set_option maxHeartbeats 800000 in
/-- The closed density formula `thm:local-density-invariants` holds over every finite
extension of ℚ₂. The proof uses Cho’s comparison of relative volumes. -/
theorem hasLocalDensity_dyadic_closedFormula :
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
  letI finalDensityMatrixMeas : MeasurableSpace M := borel M
  letI finalDensityMatrixBorel : @BorelSpace M inferInstance finalDensityMatrixMeas := ⟨rfl⟩
  letI finalDensityTangentMeas : MeasurableSpace W := borel W
  letI finalDensityTangentBorel : @BorelSpace W inferInstance finalDensityTangentMeas := ⟨rfl⟩
  letI finalDensityNormalMeas : MeasurableSpace U := borel U
  letI finalDensityNormalBorel : @BorelSpace U inferInstance finalDensityNormalMeas := ⟨rfl⟩
  letI finalDensityIsometryMeas : MeasurableSpace G := borel G
  letI finalDensityIsometryBorel : BorelSpace G := ⟨rfl⟩
  exact @choFinal_apply_normalizedMeasures M W U
    inferInstance inferInstance finalDensityMatrixMeas
    inferInstance inferInstance finalDensityTangentMeas
    inferInstance inferInstance finalDensityNormalMeas
    (gramTubeTargetLattice n A : Set M)
    (dvrCoordinateLattice (ι := Fin d) A : Set W)
    (dvrCoordinateLattice (ι := BasedLattice.GramUpperIndex n) A : Set U) _
    (@choFinal_exists_matrixHaar K inferInstance inferInstance inferInstance n
      finalDensityMatrixMeas finalDensityMatrixBorel)
    (@choFinal_exists_coordinateHaar K inferInstance inferInstance inferInstance (Fin d)
      inferInstance finalDensityTangentMeas finalDensityTangentBorel)
    (@choFinal_exists_coordinateHaar K inferInstance inferInstance inferInstance
      (BasedLattice.GramUpperIndex n) inferInstance
      finalDensityNormalMeas finalDensityNormalBorel)
    (@density_hasLocalDensity_closed_formula_of_of_normalizedMeasures
      K inferInstance inferInstance inferInstance n L
      finalDensityMatrixMeas finalDensityMatrixBorel finalDensityTangentMeas finalDensityTangentBorel
      finalDensityNormalMeas finalDensityNormalBorel finalDensityIsometryMeas finalDensityIsometryBorel)

end LocalDensityMass.Manuscript.Section08
