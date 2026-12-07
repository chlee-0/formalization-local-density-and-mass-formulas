import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderAnalyticChart
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCotangentPairing
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderInvariantPairing

/-! Directional derivatives of the étale coordinates and of the
physical forward matrix entries. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension AffineEtaleReduction CategoryTheory AlgebraicGeometry
open KaehlerDifferential Filter
open scoped Topology TensorProduct Matrix.Norms.Elementwise CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory

universe u

local instance choEntryJetPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choEntryJetCharZero : CharZero K := charZero K
local instance choEntryJetNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choEntryJetUltra : IsUltrametricDist K := ultrametric K
local instance choEntryJetProper : ProperSpace K := proper K
local instance choEntryJetDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choEntryJetFintype : Fintype (Residue K) := residueFintype K
local instance choEntryJetCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choEntryJetComplete :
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
local instance choEntryJetGroup : GrpObj (affine (A := A₀) B) :=
  (L.geometricDilatationStage D₀ m).group
local notation "H" => identityDifferential (A := A₀) B
local notation "b₀" => L.geometricDilatationSource_integralIdentityBasis D₀ m hm
local notation "bI" => L.integralInvariantBasis D₀ m hm


/-- The field directional derivative of the coordinate function itself
is the depth power times a Kronecker delta. -/
theorem gramCylinder_coordinate_fderiv
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) (j l : Fin d) :
    fderiv K (fun w : W => gramCylinderFieldFamily K L m hm c w
      (c.coordinateMap (MvPolynomial.X (ULift.up l)))) (choCylinderIntegralEmbed K z)
      (Pi.single j 1) = algebraMap A₀ K (π ^ (k + 1) * (if j = l then 1 else 0)) := by
  classical
  let a := choCylinderIntegralEmbed K z
  let e : W →L[K] K := ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin d => K) l
  let q : K := algebraMap A₀ K (π ^ (k + 1))
  let f (w : W) : K :=
    algebraMap A₀ K (c.lift 0 (c.coordinateMap (MvPolynomial.X (ULift.up l)))) + q * e w
  have hf : HasFDerivAt f (q • e) a :=
    (show HasFDerivAt (fun w : W => q * e w) (q • e) a from
      (q • e).hasFDerivAt).const_add _
  have he : f =ᶠ[𝓝 a] (fun w => gramCylinderFieldFamily K L m hm c w
      (c.coordinateMap (MvPolynomial.X (ULift.up l)))) :=
    gramCylinderFieldCoordinate_eventuallyEq K L m hm c z (ULift.up l)
  rw [← he.fderiv_eq, hf.fderiv]
  change q * ((Pi.single j (1 : K) : W) l) = _
  by_cases hj : j = l
  · subst l
    simp only [Pi.single_eq_same, if_pos rfl, if_true, mul_one] <;> rfl
  · simp only [Pi.single_eq_of_ne (Ne.symm hj), if_neg hj, mul_zero, map_zero]

/-- An integral localized pairing agreeing with the directional coordinate
jet evaluates the physical forward matrix derivative. -/
theorem gramCylinderAnalyticMap_entryJet
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) (j : Fin d)
    (ell : H →ₗ[A₀] A₀)
    (δ : letI : Algebra (Localization.Away c.denominator) A₀ := (c.lift z).toAlgebra;
      Ω[(Localization.Away c.denominator)⁄A₀] →ₗ[(Localization.Away c.denominator)] A₀)
    (hCoord : ∀ l : Fin d,
      δ (c.cotangent.reindex (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d) l) =
        (if j = l then 1 else 0))
    (hPair : ∀ l : Fin d,
      δ (Section07.awayChart_cotangentBasis bI c.denominator l) = ell (b₀ l))
    (i l : Fin n) :
    fderiv K (gramCylinderAnalyticMap K L m hm c) (choCylinderIntegralEmbed K z)
        (Pi.single j 1) i l =
      algebraMap A₀ K (π ^ (k + 1) *
        ∑ t, c.lift z (gramCylinderForwardEntry K L m hm c i t) *
          L.identityDualMatrix D₀ m ell t l) := by
  letI : Algebra (Localization.Away c.denominator) A₀ := (c.lift z).toAlgebra
  let bc := c.cotangent.reindex (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d)
  let a := choCylinderIntegralEmbed K z
  let x := gramCylinderFieldFamily K L m hm c
  have hDiff (s : (Localization.Away c.denominator)) : DifferentiableAt K (fun w => x w s) a :=
    (gramCylinderFieldFamily_analyticAt K L m hm c z s).differentiableAt
  have hjet := choCylinder_evaluationJet_eq x a (Pi.single j 1) hDiff (c.lift z)
    (gramCylinderFieldFamily_embed K L m hm c z) (π ^ (k + 1)) bc
    (fun l => c.coordinateMap (MvPolynomial.X (ULift.up l)))
    (fun l => by
      change c.cotangent.reindex (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d) l = _
      rw [Module.Basis.reindex_apply]
      exact c.cotangent_eq (ULift.up l)) δ
    (fun l => by
      have hcl : δ (bc l) = (if j = l then 1 else 0) := hCoord l
      rw [hcl]
      exact gramCylinder_coordinate_fderiv K L m hm c z j l)
  have hδ (i l : Fin n) := gramCylinder_localPairing_entry K L m hm c
    z ell δ hPair i l
  have hMap := gramCylinderAnalyticMap_analyticAt K L m hm c z
  have hRow : DifferentiableAt K (fun w => gramCylinderAnalyticMap K L m hm c w i) a :=
    (analyticAt_pi_iff.mp hMap i).differentiableAt
  -- Evaluate the two projections of the Fréchet derivative.
  have hDeriv : fderiv K (fun w : W => gramCylinderAnalyticMap K L m hm c w i) a
      (Pi.single j 1) l =
      (fderiv K (gramCylinderAnalyticMap K L m hm c) a (Pi.single j 1)) i l :=
    congrArg (fun F : W →L[K] (Fin n → K) => F (Pi.single j 1) l)
      (fderiv_apply hMap.differentiableAt i)
  have hDeriv' : fderiv K (fun w : W => gramCylinderAnalyticMap K L m hm c w i l) a
      (Pi.single j 1) =
      fderiv K (fun w : W => gramCylinderAnalyticMap K L m hm c w i) a (Pi.single j 1) l :=
    congrArg (fun F : W →L[K] K => F (Pi.single j 1)) (fderiv_apply hRow l)
  change (fderiv K (gramCylinderAnalyticMap K L m hm c) a (Pi.single j 1)) i l = _
  rw [← hDeriv, ← hDeriv']
  change fderiv K (fun w => x w (gramCylinderForwardEntry K L m hm c i l)) a
    (Pi.single j 1) = _
  rw [hjet, hδ]

end LocalDensityMass.Manuscript.Section08
