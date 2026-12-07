import LocalDensityMass.LocalDensity.Dyadic.RelativeFormDetIndices
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormRatioReindex
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderScalarWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalRelativeReindexPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalRelativeReindexCharZero : CharZero K := charZero K
local instance finalRelativeReindexNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalRelativeReindexUltra : IsUltrametricDist K := ultrametric K
local instance finalRelativeReindexProper : ProperSpace K := proper K
local instance finalRelativeReindexDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalRelativeReindexFintype : Fintype (Residue K) := residueFintype K
local instance finalRelativeReindexCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalRelativeReindexCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalRelativeReindexComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

/-- Reindex the relative evaluation simultaneously on the ambient and
symmetric columns. -/
theorem choFinal_relative_reindex (g : gPoint) (v : Fin d → T) :
    let cols : Idx → M := fun j => g.matrix * choFinal_identityColumns K L v j
    let normals : Upper → Sym := fun j => L.gramFibreDerivative g (cols (Sum.inr j))
    ((L.gramFibreMatrixBasis D m hm).reindex (choFinal_matrixIndex K L)).det cols /
      ((L.gramFibreFormsBasis).reindex (choFinal_formsULiftIndex K L)).det normals =
      L.gramFibreRelativeEvaluation (L.gramFibreMatrixBasis D m hm)
        L.gramFibreFormsBasis g
        (fun j => g.matrix * L.gramFibreIdentityColumns D v j) := by
  classical
  intro cols normals
  exact choFinal_ratio_reindex (L.gramFibreMatrixBasis D m hm)
    L.gramFibreFormsBasis
    (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d) (choFinal_formsULiftIndex K L)
    (fun j => g.matrix * L.gramFibreIdentityColumns D v j) (L.gramFibreDerivative g)

end LocalDensityMass.Manuscript.Section08
