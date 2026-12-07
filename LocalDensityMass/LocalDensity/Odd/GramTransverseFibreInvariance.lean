import LocalDensityMass.LocalDensity.Basic.MatrixIsometryGroup
import LocalDensityMass.LocalDensity.Odd.GramTransverseIsometryTranslation

/-! Left invariance of the fibre measures on the integral isometry group.

If a group acts on a measure space by measure-preserving maps, a measurable map `Ψ` to the
group is equivariant (`Ψ (h • x) = h * Ψ x`), and a measurable set `S` is invariant, then the
pushforward of the restricted measure under `Ψ` is left invariant. For the integral isometry
group of a Gram matrix over the valuation ring, acting on matrices by left multiplication,
normalized matrix Haar is invariant (checked translation lemma), so every such fibre measure
is left invariant and, when finite, is a constant multiple of Haar measure on the group.
The equivariant isometry-factor map of the integral Gram tube is supplied as a hypothesis. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace LocalDensity.Common

/-- Pushforward of an invariant restricted measure by an equivariant map is left invariant. -/
theorem isMulLeftInvariant_map_restrict_of_equivariant {H X : Type*} [Group H]
    [MeasurableSpace H] [MeasurableMul H] [MeasurableSpace X]
    (act : H → X → X) (hact : ∀ h, Measurable (act h)) (ν : Measure X)
    (hν : ∀ h, Measure.map (act h) ν = ν) (Ψ : X → H) (hΨ : Measurable Ψ)
    (hequiv : ∀ h x, Ψ (act h x) = h * Ψ x) (S : Set X) (hS : MeasurableSet S)
    (hSinv : ∀ h x, act h x ∈ S ↔ x ∈ S) :
    (Measure.map Ψ (ν.restrict S)).IsMulLeftInvariant := by
  refine ⟨fun h => ?_⟩
  rw [Measure.map_map (measurable_const_mul h) hΨ]
  have hcomp : (fun x => h * x) ∘ Ψ = Ψ ∘ act h := by
    funext x
    change h * Ψ x = Ψ (act h x)
    rw [hequiv]
  rw [hcomp, ← Measure.map_map hΨ (hact h)]
  congr 1
  have hpre : act h ⁻¹' S = S := by
    ext x
    exact hSinv h x
  conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map (hact h) hS, hν h]

end LocalDensity.Common

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.Common

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

/-- Left multiplication by an element of the integral isometry group preserves normalized
matrix Haar. -/
theorem map_leftMul_matrixIsometryGroup_addHaar [mM : MeasurableSpace M] [bM : BorelSpace M]
    (A : Subring K) (hA : IsOpen (A : Set K)) (G : Matrix (Fin n) (Fin n) A)
    (ν : Measure M) [ν.IsAddHaarMeasure] (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (u : matrixIsometryGroup G) :
    ν.map (fun X : M =>
      A.subtype.mapMatrix ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X) =
      ν := by
  obtain ⟨_, hgh, hhg, hgA, hhA⟩ := matrixIsometryGroup_map_subtype A G u
  exact map_leftMul_addHaar_eq (mM := mM) (bM := bM) A hA ν hν _ _ hgh hhg hgA hhA

/-- **Fibre invariance.** For any measurable map `Ψ` from matrices to the integral isometry
group that is equivariant for left multiplication, and any measurable set `S` invariant under
it, the pushforward of normalized matrix Haar restricted to `S` is left invariant. -/
theorem isMulLeftInvariant_map_restrict_matrixIsometryGroup
    [mM : MeasurableSpace M] [bM : BorelSpace M]
    (A : Subring K) (hA : IsOpen (A : Set K)) (G : Matrix (Fin n) (Fin n) A)
    [MeasurableSpace (matrixIsometryGroup G)] [BorelSpace (matrixIsometryGroup G)]
    (ν : Measure M) [ν.IsAddHaarMeasure] (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (Ψ : M → matrixIsometryGroup G) (hΨ : Measurable Ψ)
    (hequiv : ∀ (u : matrixIsometryGroup G) X, Ψ (A.subtype.mapMatrix
      ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X) = u * Ψ X)
    (S : Set M) (hS : MeasurableSet S)
    (hSinv : ∀ (u : matrixIsometryGroup G) X, A.subtype.mapMatrix
      ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X ∈ S ↔ X ∈ S) :
    (Measure.map Ψ (ν.restrict S)).IsMulLeftInvariant := by
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  refine isMulLeftInvariant_map_restrict_of_equivariant
    (fun (u : matrixIsometryGroup G) (X : M) => A.subtype.mapMatrix
      ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X)
    (fun (u : matrixIsometryGroup G) => (continuous_const.matrix_mul continuous_id).measurable) ν
    (fun (u : matrixIsometryGroup G) =>
      map_leftMul_matrixIsometryGroup_addHaar (mM := mM) (bM := bM) A hA G ν hν u)
    Ψ hΨ hequiv S hS hSinv

/-- **Fibre measures are Haar.** Under the same hypotheses, with `A` the closed unit ball and
`ν S` finite, the fibre measure on the compact integral isometry group is a constant multiple
of any Haar measure (the constant is Mathlib's `haarScalarFactor`). -/
theorem map_restrict_matrixIsometryGroup_eq_smul_haar
    [mM : MeasurableSpace M] [bM : BorelSpace M]
    (A : Subring K) (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (G : Matrix (Fin n) (Fin n) A)
    [MeasurableSpace (matrixIsometryGroup G)] [BorelSpace (matrixIsometryGroup G)]
    (μH : Measure (matrixIsometryGroup G)) [μH.IsHaarMeasure]
    (ν : Measure M) [ν.IsAddHaarMeasure] (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (Ψ : M → matrixIsometryGroup G) (hΨ : Measurable Ψ)
    (hequiv : ∀ (u : matrixIsometryGroup G) X, Ψ (A.subtype.mapMatrix
      ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X) = u * Ψ X)
    (S : Set M) (hS : MeasurableSet S)
    (hSinv : ∀ (u : matrixIsometryGroup G) X, A.subtype.mapMatrix
      ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X ∈ S ↔ X ∈ S)
    (hfin : ν S ≠ ∞) :
    ∃ c : NNReal, Measure.map Ψ (ν.restrict S) = c • μH := by
  have := isMulLeftInvariant_map_restrict_matrixIsometryGroup (mM := mM) (bM := bM)
    A hA G ν hν Ψ hΨ hequiv S hS hSinv
  haveI : IsFiniteMeasure (ν.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin.lt_top⟩
  haveI : CompactSpace A := compactSpace_subring_of_ball A hball
  haveI : SecondCountableTopology A := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact ⟨_, matrixIsometryGroup_measure_eq_smul G _ μH⟩

end LocalDensity.Odd.GramTransverseCoordinates
