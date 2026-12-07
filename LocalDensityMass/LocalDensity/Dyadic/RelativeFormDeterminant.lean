import LocalDensityMass.LocalDensity.Dyadic.RelativeFormMatrixWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormFormsWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeReindex
import LocalDensityMass.LocalDensity.Dyadic.RelativeTranslate
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderScalarWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalDetPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalDetCharZero : CharZero K := charZero K
local instance finalDetNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalDetUltra : IsUltrametricDist K := ultrametric K
local instance finalDetProper : ProperSpace K := proper K
local instance finalDetDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalDetFintype : Fintype (Residue K) := residueFintype K
local instance finalDetCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalDetCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalDetComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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
/-- The Gram relative-form coefficient, computed in the ambient
entry bases on the left-translated columns. -/
theorem choFinal_relative_weight_entryBases
    (order : Idx ≃ Fin n × Fin n) (g : gPoint) (v : Fin d → T) :
    let cols : Idx → M := fun j => g.matrix * choFinal_identityColumns K L v j
    let normals : Upper → Sym := fun j => L.gramFibreDerivative g (cols (Sum.inr j))
    determinantHaarWeight
      (((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det cols /
        ((Pi.basisFun K Upper).map (choFinal_upperEntries K n).symm).det normals) =
      gramDeterminantWeight K (gramRelativeCoefficient K L m hm v) := by
  classical
  intro cols normals
  let bM := (L.gramFibreMatrixBasis D m hm).reindex (choFinal_matrixIndex K L)
  let bU := (L.gramFibreFormsBasis).reindex (choFinal_formsULiftIndex K L)
  let cM := (Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm
  let cU := (Pi.basisFun K Upper).map (choFinal_upperEntries K n).symm
  have hM : determinantHaarWeight (bM.det cols) = determinantHaarWeight (cM.det cols) :=
    choFinal_matrix_weight K L m hm order cols
  have hU : determinantHaarWeight (bU.det normals) = determinantHaarWeight (cU.det normals) :=
    choFinal_forms_weight K L normals
  change determinantHaarWeight (cM.det cols / cU.det normals) = _
  calc
    _ = determinantHaarWeight (bM.det cols / bU.det normals) :=
      choFinal_weight_div_congr hM.symm hU.symm
    _ = determinantHaarWeight (L.gramFibreRelativeEvaluation (L.gramFibreMatrixBasis D m hm)
        L.gramFibreFormsBasis g
        (fun j => g.matrix * L.gramFibreIdentityColumns D v j)) :=
      congrArg determinantHaarWeight (choFinal_relative_reindex K L m hm g v)
    _ = _ := choFinal_relative_translate_weight K L m hm g v

end LocalDensityMass.Manuscript.Section08
