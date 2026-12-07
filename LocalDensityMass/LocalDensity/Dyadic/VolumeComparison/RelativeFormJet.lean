import LocalDensityMass.LocalDensity.Dyadic.RelativeFormDeterminant
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormNormalJet
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormBlockDet
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormTangentNormal
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderWeight

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace LocalDensity.GramMapDifferential VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalJetPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalJetCharZero : CharZero K := charZero K
local instance finalJetNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalJetUltra : IsUltrametricDist K := ultrametric K
local instance finalJetProper : ProperSpace K := proper K
local instance finalJetDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalJetFintype : Fintype (Residue K) := residueFintype K
local instance finalJetCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalJetCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalJetComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

set_option maxHeartbeats 800000 in
/-- The first jet gives an invertible tangent transition, with its Haar
weight measured against the same scaled integral coframe. -/
theorem choFinal_jet_equiv (order : Idx ≃ Fin n × Fin n)
    (g : gPoint) (B : M ≃L[K] W × U) (F : W →L[K] M)
    (a : Kˣ) (ha : (a : K) = ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det
      (fun p => B.symm (Sum.elim (fun j => (Pi.single j 1, 0))
        (fun j => (0, Pi.single j 1)) p)))
    (hNor : ∀ Y, (B Y).2 = choFinal_upperEntries K n (L.gramFibreDerivative g Y))
    (v : Fin d → T)
    (hTan : ∀ j, F (Pi.single j 1) =
      g.matrix * (L.physicalStableMatrixMap D (v j).val).map (algebraMap A K))
    (hWeight : gramDeterminantWeight K (gramRelativeCoefficient K L m hm v) ≠ 0) :
    ∃ e : W ≃L[K] W, e.toContinuousLinearMap = choFinal_tangentJet K B F ∧
      (distribHaarChar K a : ℝ≥0∞) * determinantHaarWeight (LinearMap.det e.toLinearEquiv.toLinearMap) =
        gramDeterminantWeight K (gramRelativeCoefficient K L m hm v) := by
  classical
  let cols : Idx → M := fun j => g.matrix * choFinal_identityColumns K L v j
  let normals : Upper → Sym := fun j => L.gramFibreDerivative g (cols (Sum.inr j))
  let normal : Upper → U := fun j => choFinal_upperEntries K n (normals j)
  let e₀ := choFinal_tangentJet K B F
  have hT (j : Fin d) : cols (Sum.inl j) = F (Pi.single j 1) := by
    rw [hTan, ← choFinal_identityColumns_tangent K L v j] <;> rfl
  have hZ (j : Fin d) : (B (cols (Sum.inl j))).2 = 0 := by
    rw [hNor]
    change choFinal_upperEntries K n (L.gramFibreDerivative g
      (g.matrix * choFinal_identityColumns K L v (Sum.inl j))) = _
    rw [choFinal_identityColumns_tangent, choFinal_tangent_normal_zero, map_zero]
  have hBlock := choFinal_block_det K order B F cols normal hT hZ
      (fun j => hNor _) (a : K) ha
  have hnormalDet : ((Pi.basisFun K Upper).map (choFinal_upperEntries K n).symm).det normals =
      (Pi.basisFun K Upper).det normal := by
    rw [Module.Basis.det_map] <;> rfl
  have hRatio := choFinal_relative_weight_entryBases K L m hm order g v
  change determinantHaarWeight
    (((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det cols /
      ((Pi.basisFun K Upper).map (choFinal_upperEntries K n).symm).det normals) = _ at hRatio
  rw [hBlock, hnormalDet] at hRatio
  have hn : (Pi.basisFun K Upper).det normal ≠ 0 := by
    intro hz
    apply hWeight
    rw [hz, mul_zero, mul_zero, div_zero] at hRatio
    simpa [determinantHaarWeight] using hRatio.symm
  rw [← mul_assoc, mul_div_cancel_right₀ _ hn] at hRatio
  have he : LinearMap.det e₀.toLinearMap ≠ 0 := by
    intro hz
    apply hWeight
    rw [show LinearMap.det (choFinal_tangentJet K B F).toLinearMap = 0 from hz,
      mul_zero] at hRatio
    simpa [determinantHaarWeight] using hRatio.symm
  let e := e₀.toContinuousLinearEquivOfDetNeZero he
  have hE : e.toContinuousLinearMap = e₀ :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero e₀ he
  refine ⟨e, hE, ?_⟩
  rw [show e.toLinearEquiv.toLinearMap = e₀.toLinearMap from congrArg ContinuousLinearMap.toLinearMap hE,
    ← hRatio, choFinal_weight_mul]
  have hw : determinantHaarWeight (a : K) = (distribHaarChar K a : ℝ≥0∞) := by
    rw [determinantHaarWeight, dif_neg a.ne_zero, show Units.mk0 (a : K) a.ne_zero = a from Units.ext rfl]
  rw [hw]

end LocalDensityMass.Manuscript.Section08
