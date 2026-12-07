import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverDisplacement
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice

/-! The tangential fit on the Gram tube in `eq:smooth-model-density`.
The cofinal normal-error condition follows from the ambient rectangle
in the same mixed chart. -/

noncomputable section

open Metric Set
open scoped Matrix.Norms.Elementwise Topology

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension

local instance relativeTangentialFitPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance relativeTangentialFitCharZero : CharZero K := FiniteExtension.charZero K
local instance relativeTangentialFitComplete : CompleteSpace K := complete_field K
local instance relativeTangentialFitUltrametric : IsUltrametricDist K := ultrametric K
local instance relativeTangentialFitProper : ProperSpace K := proper K
local instance relativeTangentialFitDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance relativeTangentialFitResidueFintype : Fintype (Residue K) := residueFintype K
local instance relativeTangentialFitResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "V" => (Upper → K)
local notation "S" => J L.gram
local notation "E" => dyadicGramRelativeTubeProduct K L
local notation "Depth" => (dyadicGramRelativeTubeValuation K L + 2 * DyadicBase.ramificationIndex (base K) + 1)

local instance relativeTangentialFitMatrixUltrametric : IsUltrametricDist M :=
  inferInstanceAs (IsUltrametricDist (Fin n → Fin n → K))

/-- On an ambient chart ball, once the literal error is sufficiently small,
the isometry factor lands in that ball exactly on the tangential tube patch. -/
theorem relativeGramTubeProduct_tangential_fit
    (c : M) (h : IsUnit (c.transpose * S).det) {t : ℝ} (ht : 0 < t)
    (hChart : MapsTo (relativeGramMixed S c h) (closedBall c t)
      (relativeGramMixedDerivative S c h '' closedBall 0 t))
    (dRect : ℕ)
    (hRectangle : ∀ r ≥ dRect,
      relativeGramTangentSlice (relativeGramMixedDerivative S c h) t ×ˢ
        relativeGramErrorBall K (n := n) r ⊆
          relativeGramMixedDerivative S c h '' closedBall 0 t) :
    ∃ depth : ℕ, ∀ r ≥ depth, ∀ (hr : Depth ≤ r) (x : RelativeGramTubePoints K L r),
      J (E r hr x).1.val ∈ closedBall c t ↔
        J x.val ∈ closedBall c t ∧
          (relativeGramMixed S c h (J x.val)).1 ∈
            relativeGramTangentSlice (relativeGramMixedDerivative S c h) t := by
  let D := relativeGramMixedDerivative S c h
  obtain ⟨d₁, hd₁⟩ := relativeGramTubeProduct_distance_eventually K L ht
  refine ⟨max d₁ dRect, fun r hDepth hr x => ?_⟩
  have hd := hd₁ r ((le_max_left _ _).trans hDepth) hr x
  let v := (relativeGramMixed S c h (J x.val)).2
  have hv : v ∈ relativeGramErrorBall K (n := n) r := by
    refine ⟨(E r hr x).2, funext fun q => ?_⟩
    have he : (J x.val).transpose * J L.gram * J x.val - J L.gram =
        J (x.val.transpose * L.gram * x.val - L.gram) := by
      rw [map_sub, map_mul, map_mul] <;> rfl
    change (((E r hr x).2.val q : A) : K) =
      ((J x.val).transpose * S * J x.val - S) q.val.1 q.val.2
    rw [he, dyadicGramRelativeTubeProduct_error] <;> rfl
  have hZero : (0 : Fin (orthogonalDimension n) → K) ∈ relativeGramTangentSlice D t := by
    change (0, (0 : V)) ∈ D '' closedBall 0 t
    exact ⟨0, mem_closedBall_self ht.le, D.map_zero⟩
  have hvAxis : (0, v) ∈ D '' closedBall 0 t :=
    hRectangle r ((le_max_right _ _).trans hDepth) ⟨hZero, hv⟩
  constructor
  · intro hg
    have hx : J x.val ∈ closedBall c t :=
      (IsUltrametricDist.dist_triangle_max _ (J (E r hr x).1.val) _).trans (max_le hd hg)
    exact ⟨hx, (relativeGramDerivativeImage_rectangle D ht _ v hvAxis).mp (hChart hx)⟩
  · rintro ⟨hx, _⟩
    have hd' : dist (J (E r hr x).1.val) (J x.val) ≤ t := by
      rw [dist_comm]
      exact hd
    exact (IsUltrametricDist.dist_triangle_max _ (J x.val) _).trans (max_le hd' hx)

end LocalDensityMass.Manuscript.Section08
