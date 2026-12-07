import LocalDensityMass.LocalDensity.Dyadic.RelativeFormBasis
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe
import LocalDensityMass.LocalDensity.Basic.GramMapDifferential
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderWeight

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace LocalDensity.GramMapDifferential VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalTangentNormalPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalTangentNormalCharZero : CharZero K := charZero K
local instance finalTangentNormalNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalTangentNormalUltra : IsUltrametricDist K := ultrametric K
local instance finalTangentNormalProper : ProperSpace K := proper K
local instance finalTangentNormalDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalTangentNormalFintype : Fintype (Residue K) := residueFintype K
local instance finalTangentNormalCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalTangentNormalCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalTangentNormalComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "T" => gramStableTangent K L
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "Idx" => Fin d ⊕ Upper
local notation "Sym" => symmetricLattice K n
local notation "gPoint" => NaiveOrthogonal.Point L.gram K

theorem choFinal_tangent_normal_zero (g : gPoint) (v : T) :
    L.gramFibreDerivative g
      (g.matrix * (L.physicalStableMatrixMap D v.val).map (algebraMap A K)) = 0 := by
  have he := L.gramFibreDerivative_left g 1
    ((L.physicalStableMatrixMap D v.val).map (algebraMap A K))
  rw [mul_one, L.gramFibreDerivative_one D, show L.stablePsi D v.val = 0 from v.property,
    map_zero, TensorProduct.tmul_zero, map_zero] at he
  exact he


end LocalDensityMass.Manuscript.Section08
