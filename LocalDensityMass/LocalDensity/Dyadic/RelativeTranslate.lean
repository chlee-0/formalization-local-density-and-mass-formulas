import LocalDensityMass.LocalDensity.Dyadic.RelativeFormDetIndices
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderScalarWeight
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalRelativeTranslatePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalRelativeTranslateCharZero : CharZero K := charZero K
local instance finalRelativeTranslateNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalRelativeTranslateUltra : IsUltrametricDist K := ultrametric K
local instance finalRelativeTranslateProper : ProperSpace K := proper K
local instance finalRelativeTranslateDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalRelativeTranslateFintype : Fintype (Residue K) := residueFintype K
local instance finalRelativeTranslateCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalRelativeTranslateCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalRelativeTranslateComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

/-- Moving from the identity to an isometry does not change
the Haar weight of the relative Gram determinant. -/
theorem choFinal_relative_translate_weight (g : gPoint) (v : Fin d → T) :
    determinantHaarWeight (L.gramFibreRelativeEvaluation (L.gramFibreMatrixBasis D m hm)
      L.gramFibreFormsBasis g
      (fun j => g.matrix * L.gramFibreIdentityColumns D v j)) =
      gramDeterminantWeight K (gramRelativeCoefficient K L m hm v) := by
  classical
  have hleft := L.gramFibreRelativeEvaluation_left (L.gramFibreMatrixBasis D m hm)
    L.gramFibreFormsBasis g 1 (L.gramFibreIdentityColumns D v)
  rw [mul_one, ← L.gramFibreInvariantEvaluation_one] at hleft
  have hdet : (g.matrix.det ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, L.gramFibrePoint_det_sq g, one_pow]
  have hw : determinantHaarWeight (g.matrix.det ^ n) = 1 := by
    change gramDeterminantWeight K (g.matrix.det ^ n) = 1
    rw [gramCylinder_weight_of_sq K 1 _ (by simpa using hdet.symm)]
    simp
  rw [hleft, choFinal_weight_mul, hw, one_mul] <;> rfl

end LocalDensityMass.Manuscript.Section08
