import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderForwardCoordinate
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderBasisCoefficients
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramPhysicalComparison

/-! Localized invariant differential pairings on the forward array. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension AffineEtaleReduction CategoryTheory AlgebraicGeometry
open KaehlerDifferential Filter
open scoped Topology TensorProduct Matrix.Norms.Elementwise CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory

universe u

local instance choInvariantPairingPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choInvariantPairingCharZero : CharZero K := charZero K
local instance choInvariantPairingNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choInvariantPairingUltra : IsUltrametricDist K := ultrametric K
local instance choInvariantPairingProper : ProperSpace K := proper K
local instance choInvariantPairingDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choInvariantPairingFintype : Fintype (Residue K) := residueFintype K
local instance choInvariantPairingCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choInvariantPairingComplete :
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
local instance choInvariantPairingGroup : GrpObj (affine (A := A₀) B) :=
  (L.geometricDilatationStage D₀ m).group
local notation "H" => identityDifferential (A := A₀) B
local notation "b₀" => L.geometricDilatationSource_integralIdentityBasis D₀ m hm
local notation "bI" => L.integralInvariantBasis D₀ m hm

/-- The coefficients of the universal forward differential in the same
invariant basis are the left matrix product of the identity coefficients. -/
theorem gramCylinder_invariantEntry_repr (i j : Fin n) (a : Fin d) :
    (bI).repr (KaehlerDifferential.D A₀ B ((u₀).matrix i j)) a =
      ∑ l, (u₀).matrix i l * algebraMap A₀ B
        (((b₀).dualBasis a) (IdentityDifferential.d B (counit (A := A₀) B) ((u₀).matrix l j))) := by
  let b : Module.Basis (Fin d) A₀ H := b₀
  let g : Fin n → B := fun l => (u₀).matrix i l
  let v : Fin n → H := fun l => IdentityDifferential.d B (counit (A := A₀) B) ((u₀).matrix l j)
  change (b.baseChange B).repr
    (invariantDifferentialEquiv B (KaehlerDifferential.D A₀ B ((u₀).matrix i j))) a =
      ∑ l, g l * algebraMap A₀ B (b.dualBasis a (v l))
  have he : invariantDifferentialEquiv B (KaehlerDifferential.D A₀ B ((u₀).matrix i j)) =
      ∑ l, g l ⊗ₜ[A₀] v l := L.integralMatrix_invariantDifferential D₀ m i j
  exact (congrArg (fun ω => (b.baseChange B).repr ω a) he).trans
    (choCylinder_baseChange_repr_sum b g v a)


/-- Evaluation of a localized integral pairing on a forward differential
is the left matrix product of the identity tangent matrix. The pairing
on every invariant column is used before taking the field image. -/
theorem gramCylinder_localPairing_entry
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p)
    (z : V) (ell : H →ₗ[A₀] A₀)
    (δ : letI : Algebra (Localization.Away c.denominator) A₀ := (c.lift z).toAlgebra; Ω[(Localization.Away c.denominator)⁄A₀] →ₗ[(Localization.Away c.denominator)] A₀)
    (hPair : ∀ l, δ (Section07.awayChart_cotangentBasis bI c.denominator l) = ell (b₀ l))
    (i j : Fin n) :
    δ (KaehlerDifferential.D A₀ (Localization.Away c.denominator) (gramCylinderForwardEntry K L m hm c i j)) =
      ∑ l, c.lift z (gramCylinderForwardEntry K L m hm c i l) *
        (L.identityDualMatrix D₀ m ell) l j := by
  letI : Algebra (Localization.Away c.denominator) A₀ := (c.lift z).toAlgebra
  letI : Algebra.FormallyEtale B (Localization.Away c.denominator) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers c.denominator)
  let bi := Section07.awayChart_cotangentBasis bI c.denominator
  let F := KaehlerDifferential.D A₀ (Localization.Away c.denominator) (gramCylinderForwardEntry K L m hm c i j)
  have hRepr (l : Fin d) : bi.repr F l =
      algebraMap B (Localization.Away c.denominator) ((bI).repr (KaehlerDifferential.D A₀ B ((u₀).matrix i j)) l) := by
    change (((bI).baseChange (Localization.Away c.denominator)).map (tensorKaehlerEquivOfFormallyEtale A₀ B (Localization.Away c.denominator))).repr F l = _
    rw [Module.Basis.map_repr]
    change ((bI).baseChange (Localization.Away c.denominator)).repr ((tensorKaehlerEquivOfFormallyEtale A₀ B (Localization.Away c.denominator)).symm
      (KaehlerDifferential.D A₀ (Localization.Away c.denominator) (algebraMap B (Localization.Away c.denominator) ((u₀).matrix i j)))) l = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    exact choCylinder_baseChange_repr_one (S := Localization.Away c.denominator) bI
      (KaehlerDifferential.D A₀ B ((u₀).matrix i j)) l
  have hscalar (a : A₀) : c.lift z (algebraMap B (Localization.Away c.denominator) (algebraMap A₀ B a)) = a := by
    rw [← IsScalarTower.algebraMap_apply A₀ B (Localization.Away c.denominator), AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hpair (l : Fin d) : δ (bi l) = ell (b₀ l) := hPair l
  change δ F = _
  calc
    δ F = ∑ a : Fin d, c.lift z (bi.repr F a) * ell (b₀ a) := by
      calc
        δ F = δ (∑ a : Fin d, bi.repr F a • bi a) :=
          congrArg (fun ω => δ ω) (bi.sum_repr F).symm
        _ = ∑ a : Fin d, δ (bi.repr F a • bi a) := map_sum δ _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [map_smul, hpair a] <;> rfl
    _ = ∑ a : Fin d, ∑ l : Fin n,
          c.lift z (gramCylinderForwardEntry K L m hm c i l) *
            (((b₀).dualBasis a) (IdentityDifferential.d B (counit (A := A₀) B)
              ((u₀).matrix l j)) * ell (b₀ a)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hRepr a, gramCylinder_invariantEntry_repr K L m hm i j a]
      simp only [map_sum, map_mul, hscalar, Finset.sum_mul, mul_assoc]
      <;> rfl
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.mul_sum]
      congr 1
      change (∑ a : Fin d, ((b₀).dualBasis a)
        (IdentityDifferential.d B (counit (A := A₀) B) ((u₀).matrix l j)) * ell (b₀ a)) =
        ell (IdentityDifferential.d B (counit (A := A₀) B) ((u₀).matrix l j))
      exact choCylinder_dual_eval_sum b₀ ell
        (IdentityDifferential.d B (counit (A := A₀) B) ((u₀).matrix l j))

end LocalDensityMass.Manuscript.Section08
