import LocalDensityMass.LocalDensity.Dyadic.Cover

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalPieceMassPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalPieceMassCharZero : CharZero K := charZero K
local instance finalPieceMassNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalPieceMassUltra : IsUltrametricDist K := ultrametric K
local instance finalPieceMassProper : ProperSpace K := proper K
local instance finalPieceMassDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalPieceMassFintype : Fintype (Residue K) := residueFintype K
local instance finalPieceMassCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalPieceMassCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalPieceMassComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalPieceMassFieldComplete : CompleteSpace K := complete_field K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "π" => DyadicBase.uniformizer D
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

variable (μM : Measure (Matrix (Fin n) (Fin n) K)) [μM.IsAddHaarMeasure]
  (μW : Measure (Fin (orthogonalDimension n) → K)) [μW.IsAddHaarMeasure]
  (μU : Measure (BasedLattice.GramUpperIndex n → K)) [μU.IsAddHaarMeasure]
  (hM : μM (gramTubeTargetLattice n (Integers K) : Set (Matrix (Fin n) (Fin n) K)) = 1)
  (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) (Integers K) :
    Set (Fin (orthogonalDimension n) → K)) = 1)
  (hU : μU (dvrCoordinateLattice (ι := BasedLattice.GramUpperIndex n) (Integers K) :
    Set (BasedLattice.GramUpperIndex n → K)) = 1)


/-- The same relative measure on a contained measurable subset is obtained
by restricting the tangent coordinates of that piece. -/
theorem choFinal_piece_subset_mass
    (C₀ : RelativeCover K L μM μW μU)
    (i : Fin C₀.relative.2.size) (s : Set G) (hs : MeasurableSet s)
    (hsub : s ⊆ C₀.relative.2.pieces i) (t : Set W) (ht : MeasurableSet t)
    (hImage : C₀.relative.2.coordinates i '' s = t)
    (hInj : InjOn (C₀.relative.2.coordinates i) (C₀.relative.2.pieces i))
    (hT : t ⊆ C₀.relative.2.tangent_image i) :
    C₀.relative.1 s =
      (distribHaarChar K (C₀.relative.2.relative_coefficient i) : ℝ≥0∞) * μW t := by
  have h := congrArg (fun ν : Measure W => ν t) (C₀.relative.2.relative_law i)
  rw [Measure.map_apply (C₀.relative.2.coordinates_measurable i) ht,
    Measure.restrict_apply (C₀.relative.2.coordinates_measurable i ht),
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply ht, inter_eq_left.mpr hT] at h
  have hpre : (C₀.relative.2.coordinates i) ⁻¹' t ∩ C₀.relative.2.pieces i = s := by
    ext g
    constructor
    · rintro ⟨hg, hp⟩
      change C₀.relative.2.coordinates i g ∈ t at hg
      rw [← hImage] at hg
      obtain ⟨g', hg', he⟩ := hg
      exact (hInj (hsub hg') hp he) ▸ hg'
    · intro hg
      refine ⟨?_, hsub hg⟩
      rw [← hImage]
      exact ⟨g, hg, rfl⟩
  rwa [hpre] at h


end LocalDensityMass.Manuscript.Section08
