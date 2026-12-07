import LocalDensityMass.LocalDensity.Dyadic.RelativeFormBaseChangeReindex
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormDetIndices
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderScalarWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalMatrixWeightPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalMatrixWeightCharZero : CharZero K := charZero K
local instance finalMatrixWeightNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalMatrixWeightUltra : IsUltrametricDist K := ultrametric K
local instance finalMatrixWeightProper : ProperSpace K := proper K
local instance finalMatrixWeightDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalMatrixWeightFintype : Fintype (Residue K) := residueFintype K
local instance finalMatrixWeightCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalMatrixWeightCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalMatrixWeightComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

open scoped TensorProduct

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)
local notation "T" => gramStableTangent K L
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "h" => Module.finrank A (symmetricLattice A n)
local notation "Idx" => Fin d ⊕ Upper
local notation "Sym" => symmetricLattice K n
local notation "gPoint" => NaiveOrthogonal.Point L.gram K

set_option maxHeartbeats 800000 in
/-- Reindexing and replacing the ambient basis by matrix entries
preserves the Haar weight of the corresponding determinant. -/
theorem choFinal_matrix_weight (order : Idx ≃ Fin n × Fin n) (v : Idx → M) :
    determinantHaarWeight (((L.gramFibreMatrixBasis D m hm).reindex (choFinal_matrixIndex K L)).det v) =
      determinantHaarWeight (((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det v) := by
  classical
  let e := (L.smoothStageBasis (L.stabilizationIndex D)).indexEquiv
    (L.cotangentSplitBasis D m hm)
  let b := (L.ambientMatrixBasis.reindex e).reindex
    (Equiv.sumCongr (Equiv.refl (Fin d)) (choFinal_formsIndex K L))
  let c := (Matrix.stdBasis A (Fin n) (Fin n)).reindex order.symm
  let E := gramMatrixScalarEquiv («A» := A) (F := K) (n := n)
  let b₀ := L.ambientMatrixBasis.reindex e
  let lifted : (Fin d ⊕ Fin h) ≃ (ULift.{u} (Fin d) ⊕ ULift.{u} (Fin h)) :=
    Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm
  have hsrc : L.gramFibreMatrixBasis D m hm =
      ((b₀.baseChange K).map E).reindex lifted := rfl
  have hb : ((L.gramFibreMatrixBasis D m hm).reindex (choFinal_matrixIndex K L)) =
      ((b.baseChange K).map E) := by
    rw [hsrc]
    exact choFinal_baseChange_map_reindex_twice b₀ E lifted
      (choFinal_matrixIndex K L) (Equiv.sumCongr (Equiv.refl (Fin d)) (choFinal_formsIndex K L))
      (fun j => by cases j <;> rfl)
  have hc : ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm) =
      ((c.baseChange K).map E) := by
    rw [← choFinal_matrixBasis_baseChange K]
    exact choFinal_baseChange_map_reindex (Matrix.stdBasis A (Fin n) (Fin n)) E order.symm
  rw [hb, hc]
  exact choFinal_weight_baseChange_basis K b c E v


end LocalDensityMass.Manuscript.Section08
