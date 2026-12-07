import LocalDensityMass.LocalDensity.Dyadic.RelativeFormBasis
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderScalarWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalDetIndicesPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalDetIndicesCharZero : CharZero K := charZero K
local instance finalDetIndicesNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalDetIndicesUltra : IsUltrametricDist K := ultrametric K
local instance finalDetIndicesProper : ProperSpace K := proper K
local instance finalDetIndicesDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalDetIndicesFintype : Fintype (Residue K) := residueFintype K
local instance finalDetIndicesCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalDetIndicesCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalDetIndicesComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

/-- The forms basis is indexed by the independent upper entries. -/
def choFinal_formsIndex : Fin h ≃ Upper :=
  L.ambientSymmetricBasis.indexEquiv
    ((Pi.basisFun A Upper).map (choFinal_upperEntries A n).symm)

/-- The lifted normal index, in the independent upper entries. -/
def choFinal_formsULiftIndex : ULift.{u} (Fin h) ≃ Upper :=
  (Equiv.ulift : ULift.{u} (Fin h) ≃ Fin h).trans (choFinal_formsIndex K L)

/-- Tangent and upper-entry indices in the order used by the mixed chart. -/
def choFinal_matrixIndex : ULift.{u} (Fin d) ⊕ ULift.{u} (Fin h) ≃ Idx :=
  Equiv.sumCongr (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d) (choFinal_formsULiftIndex K L)

/-- The matrix columns reindexed to the mixed coordinates. -/
def choFinal_identityColumns (v : Fin d → T) : Idx → M :=
  L.gramFibreIdentityColumns D v ∘ (choFinal_matrixIndex K L).symm

theorem choFinal_identityColumns_tangent (v : Fin d → T) (j : Fin d) :
    choFinal_identityColumns K L v (Sum.inl j) =
      (L.physicalStableMatrixMap D (v j).val).map (algebraMap A K) := by
  rfl


end LocalDensityMass.Manuscript.Section08
