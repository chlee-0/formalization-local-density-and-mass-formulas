import LocalDensityMass.LocalDensity.Dyadic.RelativeFormDetIndices
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderScalarWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalFormsWeightPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalFormsWeightCharZero : CharZero K := charZero K
local instance finalFormsWeightNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalFormsWeightUltra : IsUltrametricDist K := ultrametric K
local instance finalFormsWeightProper : ProperSpace K := proper K
local instance finalFormsWeightDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalFormsWeightFintype : Fintype (Residue K) := residueFintype K
local instance finalFormsWeightCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalFormsWeightCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalFormsWeightComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

/-- The symmetric basis and the upper-entry basis define the same
Haar normalization. Only a unit, not necessarily a sign, is lost. -/
theorem choFinal_forms_weight (v : Upper → Sym) :
    determinantHaarWeight (((L.gramFibreFormsBasis).reindex (choFinal_formsULiftIndex K L)).det v) =
      determinantHaarWeight (((Pi.basisFun K Upper).map (choFinal_upperEntries K n).symm).det v) := by
  classical
  let b := L.ambientSymmetricBasis.reindex (choFinal_formsIndex K L)
  let c := (Pi.basisFun A Upper).map (choFinal_upperEntries A n).symm
  let E := gramSymmetricScalarEquiv («A» := A) (F := K) (n := n)
  have hb : ((L.gramFibreFormsBasis).reindex (choFinal_formsULiftIndex K L)) = ((b.baseChange K).map E) := by
    apply DFunLike.ext
    intro j
    simp [BasedLattice.gramFibreFormsBasis, b, E, choFinal_formsULiftIndex, Module.Basis.baseChange_apply,
      Module.Basis.reindex_apply, Module.Basis.map_apply] <;> rfl
  rw [hb, ← choFinal_formsBasis_baseChange K]
  exact choFinal_weight_baseChange_basis K b c E v


end LocalDensityMass.Manuscript.Section08
