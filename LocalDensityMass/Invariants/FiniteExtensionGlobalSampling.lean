import LocalDensityMass.Invariants.FiniteExtensionContinuousTests

/-! Sampling on all integral points of the Cho model. -/

noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace LocalDensityMass.FiniteExtension

open LocalDensityMass.Manuscript.Section07

universe uC

local instance finiteExtensionGlobalSamplingInst1 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uC) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance finiteExtensionGlobalSamplingInst2 : CharZero F := charZero F
local instance finiteExtensionGlobalSamplingInst3 : NontriviallyNormedField F := normedFieldStructure F
local instance finiteExtensionGlobalSamplingInst4 : IsUltrametricDist F := ultrametric F
local instance finiteExtensionGlobalSamplingInst5 : ProperSpace F := proper F
local instance finiteExtensionGlobalSamplingInst6 : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance finiteExtensionGlobalSamplingInst7 : Fintype (Residue F) := residueFintype F
local instance finiteExtensionGlobalSamplingInst8 : CharP (Residue F) 2 := residue_charTwo F
local instance finiteExtensionGlobalSamplingInst9 : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- Global integral sample sections exist. For continuous tests their weighted
sums converge to the sum of the first-residue limits. Clopen indicators have an
exact finite-depth weight, and the constant-one weight is the number of first
residues divided by `q ^ d`. -/
theorem finiteExtension_Cylinder_globalSampling :
    let D := base F
    let B := L.wholeRhoFibreRing D
    let A := Integers F
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let red (r : ℕ) := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})
    ∀ (_ : L.geometricDilatationStage_identityDefect D 0 ≤ m),
      let Q (k : ℕ) := B →ₐ[A] R (k + 1)
      let X := B →ₐ[A] A
      let rho (k : ℕ) (x : X) := (red (k + 1)).comp x
      let Sample (k : ℕ) := {a : Q k → X // ∀ p, rho k (a p) = p}
      let d := n * (n - 1) / 2
      let q := (Nat.card (Residue F) : ℝ)
      let uX := reductionUniformSpace rho
      let value (f : X → ℝ) (k : ℕ) (a : Sample k) : ℝ :=
        letI : Finite (Q k) := L.density_Point_finite D (k + 1)
        letI : Fintype (Q k) := Fintype.ofFinite _
        (∑ p : Q k, f (a.val p)) / q ^ ((k + 1) * d)
      Nonempty (∀ k, Sample k) ∧
      (∀ (f : X → ℝ), @Continuous X ℝ uX.toTopologicalSpace inferInstance f →
        ∃ l : ℝ, ∀ a : ∀ k, Sample k,
          Tendsto (fun k => value f k (a k)) atTop (𝓝 l)) ∧
      (∀ U : Set X, @IsClopen X uX.toTopologicalSpace U → ∃ k : ℕ, ∃ S : Finset (Q k),
        U = rho k ⁻¹' (↑S : Set (Q k)) ∧
        ∀ j, k ≤ j → ∀ a : Sample j,
          value (U.indicator (fun _ => 1)) j a = (S.card : ℝ) / q ^ ((k + 1) * d)) ∧
      (∀ j (a : Sample j), value (fun _ => 1) j a = (Nat.card (Q 0) : ℝ) / q ^ d) := by
  classical
  intro D B A R s red hm Q X rho Sample d q uX value
  let : UniformSpace X := uX
  let : ∀ k, Finite (Q k) := fun k => L.density_Point_finite D (k + 1)
  let : ∀ k, Fintype (Q k) := fun _ => Fintype.ofFinite _
  let residue (k : ℕ) (p : Q k) : Q 0 := (s 1 (k + 1) (Nat.succ_pos k)).comp p
  let Branch (z : Q 0) := {x : X // rho 0 x = z}
  let Points (k : ℕ) (z : Q 0) := {p : Q k // residue k p = z}
  let BranchSample (k : ℕ) (z : Q 0) :=
    {a : Points k z → Branch z // ∀ p, rho k (a p).val = p.val}
  let : ∀ k z, Fintype (Points k z) := fun _ _ => Fintype.ofFinite _
  have factor (i j : ℕ) (h : i ≤ j) : (s i j h).comp (red j) = red i :=
    AlgHom.ext fun _ => rfl
  have residue_rho (k : ℕ) (x : X) : residue k (rho k x) = rho 0 x := by
    change (s 1 (k + 1) (Nat.succ_pos k)).comp ((red (k + 1)).comp x) = (red 1).comp x
    rw [← AlgHom.comp_assoc, factor]
  let branchUniformity (z : Q 0) := reductionUniformSpace (fun k (x : Branch z) => rho k x.val)
  have continuous_val (z : Q 0) :
      @Continuous (Branch z) X (branchUniformity z).toTopologicalSpace uX.toTopologicalSpace
        Subtype.val := by
    let : UniformSpace (Branch z) := branchUniformity z
    apply UniformContinuous.continuous
    rw [uniformContinuous_iff_le_comap]
    change branchUniformity z ≤ uX.comap Subtype.val
    dsimp only [branchUniformity, uX, reductionUniformSpace]
    rw [UniformSpace.comap_iInf]
    apply le_of_eq
    apply congrArg iInf
    funext k
    exact UniformSpace.comap_comap (uγ := (⊥ : UniformSpace (Q k)))
      (f := (Subtype.val : Branch z → X)) (g := rho k)
  have branchTest (z : Q 0) := finiteExtension_Cylinder_continuousTests F L m hm z
  have hSections (z : Q 0) : Nonempty (∀ k, BranchSample k z) := (branchTest z).1
  refine ⟨⟨fun k => ⟨fun p => (((hSections (residue k p)).some k).val ⟨p, rfl⟩).val,
    fun p => ((hSections (residue k p)).some k).property ⟨p, rfl⟩⟩⟩, ?_, ?_, ?_⟩
  · intro f hf
    have hLimit (z : Q 0) :
        ∃ l : ℝ, ∀ a : ∀ k, BranchSample k z,
          Tendsto (fun k => (∑ p : Points k z, f ((a k).val p).val) / q ^ ((k + 1) * d)) atTop (𝓝 l) := by
      have hc : @Continuous (Branch z) ℝ (branchUniformity z).toTopologicalSpace
          inferInstance (fun x => f x.val) :=
        @Continuous.comp _ _ _ (branchUniformity z).toTopologicalSpace
          uX.toTopologicalSpace _ _ _ hf (continuous_val z)
      exact (branchTest z).2.1 (fun x => f x.val) hc
    choose limit hlimit using hLimit
    refine ⟨∑ z : Q 0, limit z, fun a => ?_⟩
    let b (z : Q 0) (k : ℕ) : BranchSample k z :=
      ⟨fun p => ⟨(a k).val p.val, by
        change rho 0 ((a k).val p.val) = z
        rw [← residue_rho k, (a k).property p.val]
        exact p.property⟩, fun p => (a k).property p.val⟩
    have hsum (k : ℕ) :
        (∑ z : Q 0, (∑ p : Points k z, f ((b z k).val p).val) / q ^ ((k + 1) * d)) =
          value f k (a k) := by
      change (∑ z : Q 0, (∑ p : Points k z, f ((a k).val p.val)) / q ^ ((k + 1) * d)) =
        (∑ p : Q k, f ((a k).val p)) / q ^ ((k + 1) * d)
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      congr 1
      have hUniv (z : Q 0) : (Finset.univ : Finset (Points k z)) =
          @Finset.univ (Points k z) (Subtype.fintype (fun p : Q k => residue k p = z)) := by
        ext p
        simp only [Finset.mem_univ]
      simp_rw [hUniv]
      exact Fintype.sum_fiberwise (residue k) (fun p : Q k => f ((a k).val p))
    exact (tendsto_finsetSum _ fun z _ => hlimit z (b z)).congr' (Eventually.of_forall hsum)
  · have hRange : (⋃ z : Q 0, Set.range (Subtype.val : Branch z → X)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iUnion.mpr ⟨rho 0 x, ⟨⟨x, rfl⟩, rfl⟩⟩
    have hCompact (z : Q 0) : IsCompact (Set.range (Subtype.val : Branch z → X)) := by
      let : @CompactSpace (Branch z) (branchUniformity z).toTopologicalSpace :=
        finiteExtension_ResidueBranch_compactSpace F L m hm z
      exact @isCompact_range _ _ (branchUniformity z).toTopologicalSpace
        uX.toTopologicalSpace _ _ (continuous_val z)
    let : CompactSpace X := ⟨hRange ▸ isCompact_iUnion hCompact⟩
    have transport (k j : ℕ) (h : k ≤ j) (x : X) :
        (s (k + 1) (j + 1) (Nat.succ_le_succ h)).comp (rho j x) = rho k x := by
      change (s (k + 1) (j + 1) (Nat.succ_le_succ h)).comp ((red (j + 1)).comp x) =
        (red (k + 1)).comp x
      rw [← AlgHom.comp_assoc, factor]
    have nested (k j : ℕ) (h : k ≤ j) (x y : X) (hxy : rho j x = rho j y) :
        rho k x = rho k y := by
      rw [← transport k j h x, ← transport k j h y, hxy]
    intro U hU
    obtain ⟨k, hk⟩ := clopen_eq_preimage_reductionImage rho nested U hU
    have hf := (rho k '' U).toFinite
    let S := hf.toFinset
    have hSet : U = rho k ⁻¹' (↑S : Set (Q k)) :=
      hk.trans (congrArg (Set.preimage (rho k)) hf.coe_toFinset.symm)
    refine ⟨k, S, hSet, fun j hj a => ?_⟩
    let t := s (k + 1) (j + 1) (Nat.succ_le_succ hj)
    let test (p : Q k) : ℝ := if p ∈ S then 1 else 0
    have hIndicator (p : Q j) : U.indicator (fun _ => 1) (a.val p) = test (t.comp p) := by
      have hp := transport k j hj (a.val p)
      rw [a.property p] at hp
      rw [hSet]
      simp only [Set.indicator, mem_preimage, ← hp, test, Finset.mem_coe]
      rfl
    change (∑ p : Q j, U.indicator (fun _ => 1) (a.val p)) / q ^ ((j + 1) * d) = _
    simp_rw [hIndicator]
    rw [L.density_Cylinder_sum_refine D
      (k + 1) (j + 1) (Nat.succ_pos k) (Nat.succ_le_succ hj) test]
    congr 1
    rw [show (∑ p : Q k, test p) = ∑ _p ∈ S, (1 : ℝ) from Finset.sum_ite_mem_eq S _]
    simp
  · intro j a
    let test (_ : Q 0) : ℝ := 1
    change (∑ p : Q j, test (residue j p)) / q ^ ((j + 1) * d) = _
    rw [L.density_Cylinder_sum_refine D 1 (j + 1) (by decide) (Nat.succ_pos j) test]
    simp [test, ← Nat.card_eq_fintype_card, q, d] <;> rfl

end LocalDensityMass.FiniteExtension
