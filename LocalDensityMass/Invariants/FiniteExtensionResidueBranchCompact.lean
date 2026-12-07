import LocalDensityMass.Foundations.LocalFields.AdicRealization
import LocalDensityMass.Invariants.FiniteExtensionCoordinateCongruence
import LocalDensityMass.Invariants.StageCylinderTransport
import Mathlib.Topology.Homeomorph.Lemmas

/-! Compactness of the positive-depth residue branches. -/

noncomputable section

open Function Set Topology
open LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.FiniteExtension

universe uB

local instance residueBranchCompact_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uB) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance residueBranchCompact_charZero : CharZero F := charZero F
local instance residueBranchCompact_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance residueBranchCompact_ultrametric : IsUltrametricDist F := ultrametric F
local instance residueBranchCompact_proper : ProperSpace F := proper F
local instance residueBranchCompact_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance residueBranchCompact_residueFintype : Fintype (Residue F) := residueFintype F
local instance residueBranchCompact_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance residueBranchCompact_compactIntegers : CompactSpace (Integers F) := NormedDyadicField.integer_compact F
local instance residueBranchCompact_adicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

/-- A chart preserving all positive-depth reductions transfers compactness
from the specified first-residue coset of the coordinate space. -/
theorem residueBranch_compactSpace_of_coordinateEquiv (d : ℕ) {X : Type*} {R : ℕ → Type*}
    (rho : ∀ k, X → R k) :
    let D := base F
    let red (r : ℕ) := Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r})
    ∀ (a : ULift.{uB} (Fin d) → CongruenceRing D.uniformizer 1)
      (e : X ≃ {v : ULift.{uB} (Fin d) → Integers F // ∀ j, red 1 (v j) = a j}),
      (∀ k x y, rho k x = rho k y ↔
        ∀ j, red (k + 1) ((e x).val j) = red (k + 1) ((e y).val j)) →
      @CompactSpace X (reductionUniformSpace rho).toTopologicalSpace := by
  intro D red a e hCong
  let s : Set (Fin d → Integers F) :=
    {x | (fun j => red 1 (x j)) = fun j => a (ULift.up j)}
  let et := Equiv.piCongrLeft' (fun _ : ULift.{uB} (Fin d) => Integers F) Equiv.ulift
  let er := et.subtypeEquiv (q := fun x => x ∈ s) (by
    intro v
    change (∀ j, red 1 (v j) = a j) ↔
      (fun j => red 1 (v (ULift.up j))) = fun j => a (ULift.up j)
    exact ⟨fun h => funext fun j => h (ULift.up j), fun h j => congrFun h j.down⟩)
  let e' : X ≃ s := e.trans er
  let coord (k : ℕ) (v : s) : Fin d → CongruenceRing D.uniformizer (k + 1) :=
    fun j => red (k + 1) (v.val j)
  have hEq (k : ℕ) (x y : X) : rho k x = rho k y ↔ coord k (e' x) = coord k (e' y) := by
    rw [hCong k x y]
    exact ⟨fun h => funext fun j => h (ULift.up j), fun h j => congrFun h j.down⟩
  let depth (k : ℕ) : {r : ℕ // 0 < r} := ⟨k + 1, Nat.succ_pos k⟩
  have hsurj : Surjective depth := by
    rintro ⟨r, hr⟩
    cases r with
    | zero => exact (Nat.not_lt_zero _ hr).elim
    | succ k => exact ⟨k, Subtype.ext rfl⟩
  let coordPos (r : {r : ℕ // 0 < r}) (v : s) : Fin d → CongruenceRing D.uniformizer r.val :=
    fun j => red r.val (v.val j)
  have hsub : reductionUniformSpace coordPos = (inferInstance : UniformSpace s) :=
    (finiteExtension_coordinateCongruence_uniformity F d).2 s
  have hcoord : reductionUniformSpace coord = (inferInstance : UniformSpace s) := by
    rw [← hsub]
    exact hsurj.iInf_comp (fun r => UniformSpace.comap (coordPos r) ⊥)
  let U := reductionUniformSpace rho
  let eu : @UniformEquiv X s U (inferInstance : UniformSpace s) :=
    hcoord ▸ reductionUniformEquiv rho coord e' hEq
  let : Finite (CongruenceRing D.uniformizer 1) := D.quotient_finite 1
  have hclosed : IsClosed s :=
    (coordinateQuotient_fibre_isClopen (D.uniformizer ^ 1) (fun j => a (ULift.up j))).isClosed
  let : CompactSpace s := isCompact_iff_compactSpace.mp hclosed.isCompact
  exact eu.toHomeomorph.symm.compactSpace

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- The terminal-stage branch is compact in the topology of its
positive-depth quotient reductions. -/
theorem finiteExtension_smoothStageResidueBranch_compactSpace :
    let D := base F
    let B := (L.geometricDilatationStage D m).carrier
    let A := Integers F
    let red (r : ℕ) := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})
    ∀ (_ : L.geometricDilatationStage_identityDefect D 0 ≤ m)
      (z : B →ₐ[A] CongruenceRing D.uniformizer 1),
      let X := {x : B →ₐ[A] A // (red 1).comp x = z}
      let rho (k : ℕ) (x : X) := (red (k + 1)).comp x.val
      @CompactSpace X (reductionUniformSpace rho).toTopologicalSpace := by
  intro D B A red hm z X rho
  obtain ⟨_, i, z', _, _, _, _, E, _, hCong⟩ :=
    L.density_smoothStageCongruenceUniformEquiv D m hm z
  let d := n * (n - 1) / 2
  let a (j : ULift.{uB} (Fin d)) := z' (i (MvPolynomial.X j))
  let Y := {v : ULift.{uB} (Fin d) → A // ∀ j, red 1 (v j) = a j}
  let U := reductionUniformSpace
    (fun r : {r : ℕ // 0 < r} => fun x : X => (red r.val).comp x.val)
  let V := reductionUniformSpace
    (fun r : {r : ℕ // 0 < r} => fun v : Y => fun j => red r.val (v.val j))
  let chart := @UniformEquiv.toEquiv X Y U V E
  exact residueBranch_compactSpace_of_coordinateEquiv F d rho a chart
    (fun k x y => hCong (k + 1) (Nat.succ_pos k) x y)

/-- The Cho branch is compact in the same reduction topology used
for cylinder sums and the Borel measure comparison. -/
theorem finiteExtension_ResidueBranch_compactSpace :
    let D := base F
    let B := L.wholeRhoFibreRing D
    let A := Integers F
    let red (r : ℕ) := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})
    ∀ (_ : L.geometricDilatationStage_identityDefect D 0 ≤ m)
      (z : B →ₐ[A] CongruenceRing D.uniformizer 1),
      let X := {x : B →ₐ[A] A // (red 1).comp x = z}
      let rho (k : ℕ) (x : X) := (red (k + 1)).comp x.val
      @CompactSpace X (reductionUniformSpace rho).toTopologicalSpace := by
  intro D B A red hm z X rho
  let S := (L.geometricDilatationStage D m).carrier
  let z' := L.densityStagePointEquiv D m hm (CongruenceRing D.uniformizer 1) z
  let Y := {y : S →ₐ[A] A // (red 1).comp y = z'}
  let sigma (k : ℕ) (y : Y) := (red (k + 1)).comp y.val
  let e := L.densityStagePointEquiv D m hm A
  have hCong (r : ℕ) (x y : B →ₐ[A] A) :
      (red r).comp x = (red r).comp y ↔ (red r).comp (e x) = (red r).comp (e y) := by
    rw [← L.density_StagePointEquiv_comp D m hm (red r) x,
        ← L.density_StagePointEquiv_comp D m hm (red r) y]
    exact (L.densityStagePointEquiv D m hm _).injective.eq_iff.symm
  let e' : X ≃ Y := e.subtypeEquiv (by
    intro x
    change (red 1).comp x = z ↔ (red 1).comp (e x) = z'
    rw [← L.density_StagePointEquiv_comp D m hm (red 1) x]
    exact (L.densityStagePointEquiv D m hm _).injective.eq_iff.symm)
  let uX := reductionUniformSpace rho
  let uY := reductionUniformSpace sigma
  let eu : @UniformEquiv X Y uX uY :=
    reductionUniformEquiv rho sigma e' fun k x y => hCong (k + 1) x.val y.val
  let : @CompactSpace Y uY.toTopologicalSpace :=
    finiteExtension_smoothStageResidueBranch_compactSpace F L m hm z'
  exact eu.toHomeomorph.symm.compactSpace

end LocalDensityMass.FiniteExtension
