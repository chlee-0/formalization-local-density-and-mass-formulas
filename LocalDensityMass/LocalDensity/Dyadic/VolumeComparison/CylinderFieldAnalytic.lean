import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderFieldFamily
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderEtaleLocalization

/-! Field-valued evaluation of the localized étale coordinate family.
The integral coordinates constitute an open set in the local field. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Filter Metric Set Function
open scoped Topology Matrix.Norms.Elementwise

universe u

local instance choFieldAnalyticPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choFieldAnalyticCharZero : CharZero K := charZero K
local instance choFieldAnalyticNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choFieldAnalyticUltra : IsUltrametricDist K := ultrametric K
local instance choFieldAnalyticProper : ProperSpace K := proper K
local instance choFieldAnalyticFieldComplete : CompleteSpace K := complete_field K
local instance choFieldAnalyticDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choFieldAnalyticFintype : Fintype (Residue K) := residueFintype K
local instance choFieldAnalyticCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choFieldAnalyticCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance choFieldAnalyticComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

local notation "A₀" => Integers K
local notation "D" => base K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "B" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)
local notation "C" => L.wholeRhoFibreRing D
local notation "QDepth" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A₀)
local notation "W" => (Fin d → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "π" => DyadicBase.uniformizer D


/-- An affine coordinate of the localized étale family is analytic at the
integral point. -/
theorem gramCylinderFieldCoordinate_analyticAt
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) (j : ULift.{u} (Fin d)) :
    AnalyticAt (E := W) (F := K) K
      (fun w : W => gramCylinderFieldFamily K L m hm c w (c.coordinateMap (MvPolynomial.X j)))
      (choCylinderIntegralEmbed K z) := by
  let a : W := choCylinderIntegralEmbed K z
  let f (w : W) : K :=
    algebraMap A₀ K (c.lift 0 (c.coordinateMap (MvPolynomial.X j))) +
      algebraMap A₀ K (π ^ (k + 1)) * w j.down
  let e : W →L[K] K := ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin d => K) j.down
  have hc : AnalyticAt K (fun _ : W => algebraMap A₀ K
      (c.lift 0 (c.coordinateMap (MvPolynomial.X j)))) a := analyticAt_const
  have hq : AnalyticAt K (fun _ : W => algebraMap A₀ K (π ^ (k + 1))) a := analyticAt_const
  have h : AnalyticAt K f a := hc.fun_add (hq.fun_mul (e.analyticAt a))
  exact h.congr (gramCylinderFieldCoordinate_eventuallyEq K L m hm c z j)

/-- Every evaluation of the integral étale family is continuous at the
embedded integral point. -/
theorem gramCylinderFieldFamily_continuousAt
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) (b : Localization.Away c.denominator) :
    ContinuousAt (fun w : W => gramCylinderFieldFamily K L m hm c w b)
      (choCylinderIntegralEmbed K z) :=
  continuous_subtype_val.continuousAt.comp
    ((gramCylinderAlgebraicChart_continuous K L m hm c b).continuousAt.comp
      (choCylinderIntegralRetract_continuousAt K z))

/-- Analyticity of all matrix-entry evaluations is proved by the analytic
implicit equation theorem on the localized étale family. -/
theorem gramCylinderFieldFamily_analyticAt
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) (b : Localization.Away c.denominator) :
    AnalyticAt (E := W) (F := K) K
      (fun w : W => gramCylinderFieldFamily K L m hm c w b)
      (choCylinderIntegralEmbed K z : W) := by
  let x : W → Localization.Away c.denominator →ₐ[A₀] K :=
    gramCylinderFieldFamily K L m hm c
  let a : W := choCylinderIntegralEmbed K z
  letI : Algebra.Smooth A₀ B := L.geometricDilatationStage_smooth_of_initial_le D m hm
  letI : Algebra.FinitePresentation A₀ (Localization.Away c.denominator) :=
    Algebra.FinitePresentation.of_isLocalizationAway c.denominator
  refine choCylinder_formallyEtale_eval_analyticAt
    (K := K) (E := W) (A := A₀) (S := Localization.Away c.denominator)
    c.coordinateMap c.formallyEtale x a ?_ ?_ b
  · intro b'
    exact gramCylinderFieldFamily_continuousAt K L m hm c z b'
  · intro j
    exact gramCylinderFieldCoordinate_analyticAt K L m hm c z j

end LocalDensityMass.Manuscript.Section08
