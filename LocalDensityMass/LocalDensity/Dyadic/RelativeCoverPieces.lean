import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeIntegral
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMixedChart

/-! Partition the integral isometries into finitely many disjoint balls
within the prescribed positive local chart radii. These balls give the
local volume comparison in `eq:smooth-model-density`. -/

noncomputable section

open Function Metric Set
open scoped Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

private theorem minimalBallCover {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [IsUltrametricDist Y]
    (a : X → Y) (ha : Continuous a) (r : X → ℝ) (hr : ∀ g, 0 < r g) :
    ∃ s : Finset X,
      (∀ g, ∃ i ∈ s, a g ∈ closedBall (a i) (r i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j)) := by
  classical
  let B (i : X) := closedBall (a i) (r i)
  let covers (s : Finset X) := ∀ g, ∃ i ∈ s, a g ∈ B i
  have hAll : (univ : Set X) ⊆ ⋃ i, a ⁻¹' B i :=
    fun g _ => mem_iUnion.mpr ⟨g, mem_closedBall_self (hr g).le⟩
  obtain ⟨s₀, hs₀⟩ := isCompact_univ.elim_finite_subcover
    (fun i => a ⁻¹' B i)
    (fun i => (IsUltrametricDist.isOpen_closedBall (a i) (hr i).ne').preimage ha) hAll
  have h₀ : covers s₀ := by
    intro g
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs₀ (mem_univ g))
    obtain ⟨his, hg⟩ := mem_iUnion.mp hi
    exact ⟨i, his, hg⟩
  have hExists : ∃ k : ℕ, ∃ s : Finset X, s.card = k ∧ covers s :=
    ⟨s₀.card, s₀, rfl, h₀⟩
  obtain ⟨s, hcard, hcover⟩ := Nat.find_spec hExists
  have noSub {i j : X} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hle : B i ⊆ B j) :
      False := by
    have hErase : covers (s.erase i) := by
      intro g
      obtain ⟨x, hx, hg⟩ := hcover g
      by_cases he : x = i
      · subst x
        exact ⟨j, Finset.mem_erase.mpr ⟨hne.symm, hj⟩, hle hg⟩
      · exact ⟨x, Finset.mem_erase.mpr ⟨he, hx⟩, hg⟩
    have hlt : (s.erase i).card < Nat.find hExists :=
      (Finset.card_erase_lt_of_mem hi).trans_eq hcard
    exact Nat.find_min hExists hlt ⟨s.erase i, rfl, hErase⟩
  refine ⟨s, hcover, fun i hi j hj hne => ?_⟩
  rcases IsUltrametricDist.closedBall_subset_trichotomy (x := a i) (y := a j)
    (r := r i) (s := r j) with h | h | h
  · exact (noSub hi hj hne h).elim
  · exact (noSub hj hi hne.symm h).elim
  · exact h

open FiniteExtension

local instance relativePartitionPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance relativePartitionCharZero : CharZero K := FiniteExtension.charZero K
local instance relativePartitionComplete : CompleteSpace K := complete_field K
local instance relativePartitionUltra : IsUltrametricDist K := ultrametric K
local instance relativePartitionProper : ProperSpace K := proper K
local instance relativePartitionIntegersCompact : CompactSpace (Integers K) :=
  NormedDyadicField.integer_compact K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "MA" => Matrix (Fin n) (Fin n) A
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)
local notation "G" => RelativeGramIsometryPoints K L

local instance relativePartitionMatrixUltra : IsUltrametricDist M :=
  inferInstanceAs (IsUltrametricDist (Fin n → Fin n → K))
local instance relativePartitionMatrixComplete : CompleteSpace M :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → K))

/-- Isometries are a closed subset of the compact integral matrices. -/
theorem relativeGramIsometry_compactSpace : CompactSpace G := by
  letI relativePartitionIntegralMatrixCompact : CompactSpace MA :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → A))
  have h : IsClosed {g : MA | g.transpose * L.gram * g = L.gram} :=
    isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id) continuous_const
  exact isCompact_iff_compactSpace.mp h.isCompact

/-- The embedding into field matrices is continuous in the coordinates. -/
theorem relativeGramIsometry_continuous_embedding : Continuous (fun g : G => J g.val) := by
  have h : Topology.IsEmbedding (J : MA → M) := by
    change Topology.IsEmbedding (fun X : MA => X.map (Subtype.val : A → K))
    exact Topology.IsEmbedding.subtypeVal.matrix_map
  exact h.continuous.comp continuous_subtype_val

/-- Select a finite disjoint subcover from any choice of positive chart radii
on the integral Gram isometry fibre. -/
theorem relativeGramIsometry_finite_disjoint_balls (r : G → ℝ) (hr : ∀ g, 0 < r g) :
    ∃ (size : ℕ) (c : Fin size → G),
      Pairwise (fun i j => Disjoint (closedBall (J (c i).val) (r (c i)))
        (closedBall (J (c j).val) (r (c j)))) ∧
      ∀ g : G, ∃ i, J g.val ∈ closedBall (J (c i).val) (r (c i)) := by
  classical
  letI relativePartitionFibreCompact := relativeGramIsometry_compactSpace K L
  obtain ⟨s, hcover, hd⟩ := minimalBallCover (fun g : G => J g.val)
    (relativeGramIsometry_continuous_embedding K L) r hr
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, fun i => (e i).val, ?_, ?_⟩
  · intro i j hij
    refine hd (e i).val (e i).property (e j).val (e j).property ?_
    exact fun h => hij (e.injective (Subtype.ext h))
  · intro g
    obtain ⟨c, hc, hg⟩ := hcover g
    let i : ↥s := ⟨c, hc⟩
    refine ⟨e.symm i, ?_⟩
    simpa only [e.apply_symm_apply] using hg

local notation "S" => J L.gram

/-- The field image of the integral isometry satisfies the same
Gram equation at the centre of its chart. -/
theorem relativeGramCentre_gram (g : RelativeGramIsometryPoints K L) :
    (J g.val).transpose * S * J g.val = S := by
  have hg := congrArg (fun X => J X) g.property
  rw [map_mul, map_mul] at hg
  exact hg

/-- The mixed derivative is invertible at every integral chart centre. -/
theorem relativeGramCentre_normal_det_isUnit (g : RelativeGramIsometryPoints K L) :
    IsUnit ((J g.val).transpose * S).det := by
  have hg := (Matrix.isUnit_iff_isUnit_det g.val).mp (dyadicGramIsometry_isUnit K L g)
  rw [Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det]
  exact (hg.map (Subring.subtype A)).mul (isUnit_iff_ne_zero.mpr L.generic_det_ne_zero)

/-- The integral isometry embedded as the centre of its ambient chart. -/
abbrev choRelativeCoverCentre (g : RelativeGramIsometryPoints K L) : M := J g.val

/-- The derivative for the mixed chart centred at the isometry. -/
abbrev choRelativeCoverDerivative (g : RelativeGramIsometryPoints K L) :
    M ≃L[K] ((Fin (orthogonalDimension n) → K) × (BasedLattice.GramUpperIndex n → K)) :=
  relativeGramMixedDerivative S (choRelativeCoverCentre K L g)
    (relativeGramCentre_normal_det_isUnit K L g)

/-- The mixed map with the literal Gram error as its normal coordinate. -/
abbrev choRelativeCoverMixed (g : RelativeGramIsometryPoints K L) :
    M → (Fin (orthogonalDimension n) → K) × (BasedLattice.GramUpperIndex n → K) :=
  relativeGramMixed S (choRelativeCoverCentre K L g)
    (relativeGramCentre_normal_det_isUnit K L g)

/-- The local inverse is used only for the geometry of the slices. -/
theorem choRelativeCoverMixed_bijOn_smallBall (g : RelativeGramIsometryPoints K L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t ≤ ρ →
      BijOn (choRelativeCoverMixed K L g) (closedBall (choRelativeCoverCentre K L g) t)
        (choRelativeCoverDerivative K L g '' closedBall 0 t) := by
  let c := choRelativeCoverCentre K L g
  let f := choRelativeCoverMixed K L g
  let D := choRelativeCoverDerivative K L g
  let h := relativeGramCentre_normal_det_isUnit K L g
  have hS : Matrix.IsSymm S := congrArg (fun X => J X) L.gram_symmetric.eq
  have hf : HasStrictFDerivAt f D.toContinuousLinearMap c :=
    relativeGramMixed_strictDerivative S c h hS
  have hZero : D.symm (f c) = 0 := by
    change D.symm (relativeGramMixed S c h c) = 0
    rw [relativeGramMixed_center S c h (relativeGramCentre_gram K L g), map_zero]
  obtain ⟨ρ, hρ, _, hBij⟩ := LocalDensity.strictDerivative_closedBall_comparison f D c hf
  refine ⟨ρ, hρ, fun t ht htle => ?_⟩
  rw [← hZero]
  exact hBij c t (mem_closedBall_self hρ.le) ht.le htle

/-- A finite family of ambient balls partitioning the integral isometries. -/
structure RelativeCoverPieces where
  size : ℕ
  point : Fin size → RelativeGramIsometryPoints K L
  radius : Fin size → ℝ
  radius_pos : ∀ i, 0 < radius i
  disjoint : Pairwise (fun i j =>
    Disjoint (closedBall (choRelativeCoverCentre K L (point i)) (radius i))
      (closedBall (choRelativeCoverCentre K L (point j)) (radius j)))
  covers : ∀ g : RelativeGramIsometryPoints K L,
    ∃ i, J g.val ∈ closedBall (choRelativeCoverCentre K L (point i)) (radius i)

/-- Choose a finite cover from a prescribed positive radius at every isometry, retaining the radius chosen at each selected centre. -/
theorem choRelativeCoverPieces_exists (r : RelativeGramIsometryPoints K L → ℝ)
    (hr : ∀ g, 0 < r g) :
    ∃ P : RelativeCoverPieces K L, ∀ i, P.radius i = r (P.point i) := by
  obtain ⟨N, g, hDisj, hCover⟩ := relativeGramIsometry_finite_disjoint_balls K L r hr
  exact ⟨⟨N, g, fun i => r (g i), fun i => hr (g i), hDisj, hCover⟩, fun _ => rfl⟩

end LocalDensityMass.Manuscript.Section08
