import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure

/-! The normal error factor has the Haar mass of a uniformizer dilation of
the integral upper-triangular coordinate lattice, including its diagonal.
This calculation does not use the count of integral isometries. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise NNReal Topology

namespace LocalDensityMass.Manuscript.Section08

open LocalDensityMass.FiniteExtension
open LocalDensity (dvrCoordinateLattice)

local instance choRelativeNormalMassInst1 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

local instance choRelativeNormalMassInst2 : CharZero K := charZero K
local instance choRelativeNormalMassInst3 : NontriviallyNormedField K := normedFieldStructure K
local instance choRelativeNormalMassInst4 : IsUltrametricDist K := ultrametric K
local instance choRelativeNormalMassInst5 : ProperSpace K := proper K
local instance choRelativeNormalMassInst6 : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRelativeNormalMassInst7 : Finite (IsLocalRing.ResidueField (Integers K)) := (integer_facts K).2.2
local instance choRelativeNormalMassInst8 : Fintype (Residue K) := residueFintype K
local instance choRelativeNormalMassInst9 : CharP (Residue K) 2 := residue_charTwo K
local instance choRelativeNormalMassInst10 : CompactSpace (Integers K) := NormedDyadicField.integer_compact K

private abbrev choRelativeNormalUniformizer : Integers K := DyadicBase.uniformizer (base K)

variable {n : ℕ}

local notation "A" => Integers K
local notation "π" => choRelativeNormalUniformizer K
local notation "πK" => Subtype.val (choRelativeNormalUniformizer K)
local notation "I" => IsLocalRing.maximalIdeal (Integers K)
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "V" => Upper → K

private theorem choRelativeNormalBall_image (r : ℕ) :
    relativeGramErrorBall K (n := n) r =
      (fun x : V => fun p => πK ^ r * x p) ''
        (dvrCoordinateLattice (ι := Upper) A : Set V) := by
  have hI : I ^ r = Ideal.span {π ^ r} := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  ext y
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    choose x hx using fun p => Ideal.mem_span_singleton.mp (hI ▸ hz p)
    refine ⟨fun p => (x p : K), ⟨x, trivial, rfl⟩, funext fun p => ?_⟩
    change πK ^ r * (x p : K) = (z p : K)
    rw [hx p, Subring.coe_mul, Subring.coe_pow]
  · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩
    refine ⟨⟨fun p => π ^ r * z p, fun p => hI.symm ▸
      Ideal.mem_span_singleton.mpr ⟨z p, rfl⟩⟩, funext fun p => ?_⟩
    change ((π ^ r * z p : A) : K) = πK ^ r * (z p : K)
    rw [Subring.coe_mul, Subring.coe_pow]

private theorem choRelativeNormalBall_isClosed (r : ℕ) :
    IsClosed (relativeGramErrorBall K (n := n) r) := by
  have h : relativeGramErrorBall K (n := n) r =
      range fun z : Upper → A => fun p => πK ^ r * (z p : K) := by
    rw [choRelativeNormalBall_image]
    ext y
    constructor
    · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, trivial, rfl⟩, rfl⟩
  rw [h]
  exact (isCompact_range (continuous_pi fun p =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply p)))).isClosed

theorem choRelativeNormalBall_mass [MeasurableSpace V] [BorelSpace V]
    (μV : Measure V) [μV.IsAddHaarMeasure]
    (hV : μV (dvrCoordinateLattice (ι := Upper) A : Set V) = 1) (r : ℕ) :
    μV (relativeGramErrorBall K (n := n) r) =
      ((Nat.card (Residue K) : ℝ≥0∞) ^ (r * (n * (n + 1) / 2)))⁻¹ := by
  have hAeq : (A : Set K) = Metric.closedBall 0 1 := by
    ext x
    change x ∈ NormedDyadicField.Integers K ↔ x ∈ Metric.closedBall (0 : K) 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (NormedDyadicField.integer_mem_iff K x)
  have hA : IsOpen (A : Set K) := by
    rw [hAeq]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  let f : V → V := fun x p => πK ^ r * x p
  have hf : Measurable f := (continuous_pi fun p =>
    continuous_const.mul (continuous_apply p)).measurable
  have hπK : πK ≠ 0 :=
    fun h => (base K).uniformizer_irreducible.ne_zero (Subtype.ext h)
  have hfinj : Injective f := by
    intro x y h
    exact funext fun p => mul_left_cancel₀ (pow_ne_zero r hπK) (congrFun h p)
  let B := relativeGramErrorBall K (n := n) r
  have hpre : f ⁻¹' B = (dvrCoordinateLattice (ι := Upper) A : Set V) := by
    rw [show B = f '' (dvrCoordinateLattice (ι := Upper) A : Set V) from choRelativeNormalBall_image K r,
      hfinj.preimage_image]
  have hm := LocalDensity.map_addHaar_uniformizerPow A hA π
    (base K).uniformizer_irreducible r μV hV
  have h := congrArg (fun μ : Measure V => μ B) hm
  change (Measure.map f μV) B = _ at h
  rw [Measure.map_apply hf (choRelativeNormalBall_isClosed K r).measurableSet, hpre, hV,
    Measure.smul_apply, smul_eq_mul, Nat.cast_pow, (base K).hankeQ_eq_card,
    gramUpperIndex_card, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (n + 1) n, ← Nat.card_eq_fintype_card] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h.symm)

/-- The normal factor is measurable for the literal upper-entry ideal ball. -/
theorem choRelativeNormalBall_measurable [MeasurableSpace V] [BorelSpace V] (r : ℕ) :
    MeasurableSet (relativeGramErrorBall K (n := n) r) :=
  (choRelativeNormalBall_isClosed K r).measurableSet

end LocalDensityMass.Manuscript.Section08
