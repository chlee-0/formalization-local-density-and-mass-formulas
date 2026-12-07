import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CoframeCylinder

/-! Retain the localized coordinate functions of the centered cylinder
parametrization, not just the existential measurable equivalence.
The stage finite-parameter theorem supplies the localized
branch lift and its finite evaluations on the whole Cho fibre. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Section07 Set Filter Topology
open scoped Topology

universe u

local instance choAlgChartPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choAlgChartCharZero : CharZero K := charZero K
local instance choAlgChartNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choAlgChartUltra : IsUltrametricDist K := ultrametric K
local instance choAlgChartProper : ProperSpace K := proper K
local instance choAlgChartDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choAlgChartFintype : Fintype (Residue K) := residueFintype K
local instance choAlgChartCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choAlgChartCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance choAlgChartComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "B" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "π" => DyadicBase.uniformizer D
local notation "red" => gramReduction L D

local instance choAlgChartMeas : MeasurableSpace X := choIntegralBorel L D
local instance choAlgChartCoordMeas : MeasurableSpace V := borel V
local instance choAlgChartCoordBorel : BorelSpace V := ⟨rfl⟩

/-- A centered chart with its polynomial coordinate arrow on the one
localized terminal stage. Its finite factors are on the same chart. -/
structure GramCylinderAlgebraicChart (k : ℕ) (p : C →ₐ[A] R (k + 1)) where
  chart : V ≃ {x : X // red k x = p}
  denominator : B
  coordinateMap : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away denominator
  formallyEtale : letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away denominator) :=
      coordinateMap.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away denominator)
  cotangent : Module.Basis (ULift.{u} (Fin d)) (Localization.Away denominator) Ω[Localization.Away denominator⁄A]
  cotangent_eq : ∀ j, cotangent j = KaehlerDifferential.D A (Localization.Away denominator)
    (coordinateMap (MvPolynomial.X j))
  lift : V → Localization.Away denominator →ₐ[A] A
  restrict_lift : ∀ z, (lift z).comp (Algebra.algHom A B (Localization.Away denominator)) =
    L.densityStagePointEquiv D m hm A (chart z).val
  coordinate_lift : ∀ z j, lift z (coordinateMap (MvPolynomial.X j)) =
    lift 0 (coordinateMap (MvPolynomial.X j)) + π ^ (k + 1) * z j.down
  factor : ∀ j : ℕ, ∃ a : ℕ, ∃ map : (Fin d → R a) → (C →ₐ[A] R (j + 1)),
    ∀ z : V, red j (chart z).val = map (fun t => Ideal.Quotient.mk (Ideal.span {π ^ a}) (z t))

/-- Strengthening of the witness in `gramCylinderChart_exists`: keep the
étale map and the same finite parameters used in its proof. -/
theorem gramCylinderAlgebraicChart_exists
    (k : ℕ) (p : C →ₐ[A] R (k + 1)) (x₀ : {x : X // red k x = p}) :
    ∃ c : GramCylinderAlgebraicChart K L m hm k p, c.chart 0 = x₀ := by
  let r := k + 1
  let s := DyadicBase.densityQuotientReductionLE D
  let tr (T : Type u) [CommRing T] [Algebra A T] : (C →ₐ[A] T) ≃ (B →ₐ[A] T) :=
    L.densityStagePointEquiv D m hm T
  let w := tr (R r) p
  let q := (s 1 r (Nat.succ_pos k)).comp w
  obtain ⟨U, hU⟩ := L.density_StageCylinderEquiv D m hm r (Nat.succ_pos k) p
  obtain ⟨f, i, q', hf, hq, he, ⟨_, b, hb, _⟩, e, _, heval, _, stage⟩ :=
    L.density_smoothStageCylinderFiniteParameters D m hm q
  let wStage : {x : B →ₐ[A] R r // (s 1 r (Nat.succ_pos k)).comp x = q} := ⟨w, rfl⟩
  obtain ⟨N, E, hZero, hCoord, hIntegral, _⟩ := stage r (Nat.succ_pos k) wStage (U x₀)
  let liftIndex (T : Type u) : (Fin d → T) ≃ (ULift.{u} (Fin d) → T) :=
    Equiv.arrowCongr (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d).symm (Equiv.refl T)
  let chart : V ≃ {x : X // red k x = p} := ((liftIndex A).trans N).trans U.symm
  have hchart (v : V) : tr A (chart v).val = (N (liftIndex A v)).val.val :=
    (hU (chart v)).symm.trans (congrArg (fun y => y.val.val) (U.apply_symm_apply _))
  have hzero : chart 0 = x₀ := by
    change U.symm (N 0) = x₀
    rw [hZero, U.symm_apply_apply]
  let redA := Ideal.Quotient.mkₐ A (Ideal.span {π ^ 1})
  have hJ : Ideal.span {π ^ 1} = IsLocalRing.maximalIdeal A := by
    rw [pow_one, (base K).uniformizer_irreducible.maximalIdeal_eq]
  letI choChartFirstMaximal : (Ideal.span {π ^ 1}).IsMaximal :=
    hJ.symm ▸ inferInstanceAs ((IsLocalRing.maximalIdeal A).IsMaximal)
  letI choChartFirstField : Field (R 1) := Ideal.Quotient.field _
  letI choChartLocal : IsLocalHom redA.toRingHom := by
    constructor
    intro a ha
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro h
    exact ha.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.symm ▸ h))
  let j := Algebra.algHom A B (Localization.Away f)
  let E₀ := awayChart_residueFibreEquiv redA f q'
  let y (v : V) : Localization.Away f →ₐ[A] A :=
    (E₀.symm ⟨(N (liftIndex A v)).val.val,
      (N (liftIndex A v)).val.property.trans hq.symm⟩).val
  have hy (v : V) : (y v).comp j = (N (liftIndex A v)).val.val :=
    congrArg Subtype.val (E₀.apply_symm_apply _)
  refine ⟨⟨chart, f, i, he, b, hb, y, fun v => (hy v).trans (hchart v).symm, ?_, ?_⟩, hzero⟩
  · intro v t
    have h0 : N (liftIndex A (0 : V)) = U x₀ := hZero
    have hv : (e (N (liftIndex A v)).val).val t = y v (i (MvPolynomial.X t)) :=
      heval (N (liftIndex A v)).val (y v) (hy v) t
    have hz : (e (U x₀).val).val t = y 0 (i (MvPolynomial.X t)) :=
      (congrArg (fun a => (e a.val).val t) h0.symm).trans
        (heval (N (liftIndex A 0)).val (y 0) (hy 0) t)
    calc
      _ = (e (N (liftIndex A v)).val).val t := hv.symm
      _ = (e (U x₀).val).val t + π ^ r * (liftIndex A v) t :=
        hCoord (liftIndex A v) t
      _ = _ := congrArg (fun a : A => a + π ^ r * v t.down) hz
  · intro l
    let a := l + 1
    let down := s (l + 1) (r + a) (Nat.le_add_left _ _)
    refine ⟨a, fun z => down.comp ((tr (R (r + a))).symm (E a (liftIndex _ z)).val), ?_⟩
    intro v
    let redFine := Ideal.Quotient.mkₐ A (Ideal.span {π ^ (r + a)})
    have hFine : (tr (R (r + a))).symm
        (E a (liftIndex (R a) (fun t => Ideal.Quotient.mk (Ideal.span {π ^ a}) (v t)))).val =
        redFine.comp (chart v).val := by
      apply (tr (R (r + a))).injective
      rw [Equiv.apply_symm_apply, L.density_StagePointEquiv_comp, hchart]
      exact hIntegral a (liftIndex A v)
    calc
      red l (chart v).val = down.comp (redFine.comp (chart v).val) :=
        AlgHom.ext fun _ => rfl
      _ = _ := congrArg (fun t => down.comp t) hFine.symm

/-- The already established Borel chart theorem applies to the retained
finite factors, without choosing a second chart. -/
theorem gramCylinderAlgebraicChart_measurable
    {k : ℕ} {p : C →ₐ[A] R (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) :
    Measurable (fun z => (c.chart z).val) :=
  gramCylinderChart_measurable K L _ c.factor

include hm in
/-- The algebraic chart also gives a measurable chart at the same centre. -/
theorem gramCylinderChart_exists_fromAlgebraicChart
    (k : ℕ) (p : C →ₐ[A] R (k + 1)) (x₀ : {x : X // red k x = p}) :
    ∃ chart : V ≃ {x : X // red k x = p}, chart 0 = x₀ ∧
      Measurable (fun z => (chart z).val) := by
  obtain ⟨c, hc⟩ := gramCylinderAlgebraicChart_exists K L m hm k p x₀
  exact ⟨c.chart, hc, gramCylinderAlgebraicChart_measurable K L m hm c⟩

/-- Evaluation of every element of the localized stage is continuous on
this same chart. Congruent whole-Cho points give congruent local lifts by
uniqueness of restriction from the away localization. -/
theorem gramCylinderAlgebraicChart_continuous
    {k : ℕ} {p : C →ₐ[A] R (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p)
    (b : Localization.Away c.denominator) :
    Continuous (fun z : V => c.lift z b) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine ((NormedDyadicField.integer_isAdic K).hasBasis_nhds (c.lift z b)).tendsto_right_iff.mpr ?_
  intro r _
  obtain ⟨a, map, hmap⟩ := c.factor r
  let qr (v : V) := fun j => Ideal.Quotient.mk (Ideal.span {π ^ a}) (v j)
  letI : Finite (R a) := FiniteExtension.congruence_finite K a
  have hOpen := (coordinateQuotient_fibre_isClopen (π ^ a) (qr z)).isOpen
  filter_upwards [hOpen.mem_nhds (show qr z = qr z from rfl)] with v hv
  have hRed : red r (c.chart v).val = red r (c.chart z).val :=
    (hmap v).trans ((congrArg map hv).trans (hmap z).symm)
  let q := Ideal.Quotient.mkₐ A (Ideal.span {π ^ (r + 1)})
  have hl : q.comp (c.lift v) = q.comp (c.lift z) := by
    apply awayChart_restrict_injective c.denominator
    change (q.comp (c.lift v)).comp (Algebra.algHom A B (Localization.Away c.denominator)) =
      (q.comp (c.lift z)).comp (Algebra.algHom A B (Localization.Away c.denominator))
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, c.restrict_lift, c.restrict_lift,
      ← L.density_StagePointEquiv_comp, ← L.density_StagePointEquiv_comp]
    exact congrArg (L.densityStagePointEquiv D m hm (R (r + 1))) hRed
  have hd := Ideal.Quotient.eq.mp (AlgHom.congr_fun hl b)
  have hJ : Ideal.span {π ^ (r + 1)} = IsLocalRing.maximalIdeal A ^ (r + 1) := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hmem : c.lift v b - c.lift z b ∈ IsLocalRing.maximalIdeal A ^ r :=
    Ideal.pow_le_pow_right (Nat.le_succ r) (hJ ▸ hd)
  exact ⟨c.lift v b - c.lift z b, hmem, by abel⟩

end LocalDensityMass.Manuscript.Section08
