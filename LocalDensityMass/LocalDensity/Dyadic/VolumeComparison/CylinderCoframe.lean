import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderEntryJet
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderPhysicalCoframe

/-! The first jet of the analytic physical matrix chart is left translation
of the integral tangent basis dual to its localized coordinate
differentials. The invariant differential identity and scalar specialization
of the integral bases give the localized pairings. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension AffineEtaleReduction CategoryTheory AlgebraicGeometry
open KaehlerDifferential Filter
open scoped Topology TensorProduct Matrix.Norms.Elementwise CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory

universe u

local instance choChartCoframePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choChartCoframeCharZero : CharZero K := charZero K
local instance choChartCoframeNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choChartCoframeUltra : IsUltrametricDist K := ultrametric K
local instance choChartCoframeProper : ProperSpace K := proper K
local instance choChartCoframeDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choChartCoframeFintype : Fintype (Residue K) := residueFintype K
local instance choChartCoframeCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choChartCoframeComplete :
  IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

local notation "A₀" => Integers K
local notation "D₀" => base K
variable {n : ℕ} (L : BasedLattice (Integers K) K n)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D₀ m)
local notation "C" => L.wholeRhoFibreRing D₀
local notation "QDepth" => CongruenceRing (DyadicBase.uniformizer D₀)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A₀)
local notation "W" => (Fin d → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "T" => gramStableTangent K L
local notation "π" => DyadicBase.uniformizer D₀
local notation "u₀" => L.universalPoint D₀ m
local instance choChartCoframeGroup : GrpObj (affine (A := A₀) B) :=
  (L.geometricDilatationStage D₀ m).group
local notation "H" => identityDifferential (A := A₀) B
local notation "b₀" => L.geometricDilatationSource_integralIdentityBasis D₀ m hm
local notation "bI" => L.integralInvariantBasis D₀ m hm


/-- Integral coframe of the analytic chart, before the common-cover
transition. Specializing the dual of the localized coordinate basis and
then applying the cotangent-kernel equivalence produces a basis
at every point. The first jet scales it by the cylinder depth. -/
theorem gramCylinderAnalyticMap_basis
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) :
    ∃ b : Module.Basis (Fin d) A₀ T,
      ∀ j, fderiv K (gramCylinderAnalyticMap K L m hm c) (choCylinderIntegralEmbed K z)
        (Pi.single j 1) =
      gramCylinderAnalyticMap K L m hm c (choCylinderIntegralEmbed K z) *
        (L.physicalStableMatrixMap D₀ (gramCoframeScale L D₀ (k + 1) (b j)).val).map
          (algebraMap A₀ K) := by
  classical
  letI : Algebra (Localization.Away c.denominator) A₀ := (c.lift z).toAlgebra
  let bc := c.cotangent.reindex (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d)
  let bi := Section07.awayChart_cotangentBasis bI c.denominator
  obtain ⟨ell, δ, hCoord, hPair⟩ :=
    choCylinder_integralDualBasis (c.lift z) bc bi b₀
  let b := ell.map (L.cotangentKernelEquiv D₀ m hm)
  refine ⟨b, ?_⟩
  intro j
  let gA : Matrix (Fin n) (Fin n) A₀ :=
    fun i l => c.lift z (gramCylinderForwardEntry K L m hm c i l)
  have hg : gA.map (algebraMap A₀ K) =
      gramCylinderAnalyticMap K L m hm c (choCylinderIntegralEmbed K z) := by
    apply Matrix.ext
    intro i l
    change algebraMap A₀ K (c.lift z (gramCylinderForwardEntry K L m hm c i l)) =
      gramCylinderFieldFamily K L m hm c (choCylinderIntegralEmbed K z)
        (gramCylinderForwardEntry K L m hm c i l)
    rw [gramCylinderFieldFamily_embed] <;> rfl
  have hMat : L.physicalStableMatrixMap D₀
        (gramCoframeScale L D₀ (k + 1) (b j)).val =
      (π ^ (k + 1) : A₀) • L.identityDualMatrix D₀ m (ell j) := by
    change L.physicalStableMatrixMap D₀
      (gramCoframeScale L D₀ (k + 1)
        ((ell.map (L.cotangentKernelEquiv D₀ m hm)) j)).val = _
    rw [Module.Basis.map_apply]
    exact choCylinder_scaledCotangentMatrix L D₀ m hm (k + 1) (ell j)
  apply Matrix.ext
  intro i l
  calc
    _ = algebraMap A₀ K (π ^ (k + 1) *
        ∑ t, gA i t * L.identityDualMatrix D₀ m (ell j) t l) :=
      gramCylinderAnalyticMap_entryJet K L m hm c z j (ell j) (δ j)
        (hCoord j) (hPair j) i l
    _ = (gA.map (algebraMap A₀ K) *
        ((π ^ (k + 1) : A₀) • L.identityDualMatrix D₀ m (ell j)).map
          (algebraMap A₀ K)) i l :=
      choCylinder_mappedMatrix_smul_mul_entry (algebraMap A₀ K) (π ^ (k + 1))
        gA (L.identityDualMatrix D₀ m (ell j)) i l
    _ = _ := by rw [hg, ← hMat]

end LocalDensityMass.Manuscript.Section08
