import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverPieces
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice

/-! The zero slice on the Gram fibre in `eq:smooth-model-density`.
The recovery graph expresses the ambient chart on points of the zero fibre. -/

noncomputable section

open Metric Set
open scoped Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension GramTubeSupport
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

local instance relativeZeroChartPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance relativeZeroChartCharZero : CharZero K := FiniteExtension.charZero K
local instance relativeZeroChartComplete : CompleteSpace K := complete_field K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "MA" => Matrix (Fin n) (Fin n) A
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)
local notation "G" => RelativeGramIsometryPoints K L
local notation "S" => J L.gram
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "V" => (Upper → K)

private theorem integral_gram_of_zeroSlice (Y : MA) (c : M)
    (h : IsUnit (c.transpose * S).det)
    (he : (relativeGramMixed S c h (J Y)).2 = 0) :
    Y.transpose * L.gram * Y = L.gram := by
  have hMap : (J Y).transpose * S * J Y - S =
      J (Y.transpose * L.gram * Y - L.gram) := by
    rw [map_sub, map_mul, map_mul] <;> rfl
  have hu : upperError K L Y = 0 := by
    funext q
    apply Subtype.ext
    have hn := congrFun he q
    change ((J Y).transpose * S * J Y - S) q.val.1 q.val.2 = 0 at hn
    rw [hMap] at hn
    exact hn
  have hm := completion_upperError K L Y
  rw [hu] at hm
  have hZero : BasedLattice.gramSymmOfUpper (0 : Upper → A) = 0 := by
    ext i j
    simp only [BasedLattice.gramSymmOfUpper, Matrix.of_apply]
    split <;> rfl
  rw [hZero] at hm
  exact sub_eq_zero.mp hm.symm

/-- On an integral chart ball the zero fibre has precisely the tangential
coordinates cut out by the same derivative ball. -/
theorem relativeGramZeroFibre_homeomorph (c : M) (h : IsUnit (c.transpose * S).det) (t : ℝ)
    (hIntegral : closedBall c t ⊆ (gramTubeTargetLattice n A : Set M))
    (hBij : BijOn (relativeGramMixed S c h) (closedBall c t)
      (relativeGramMixedDerivative S c h '' closedBall 0 t)) :
    let piece := {g : G | J g.val ∈ closedBall c t}
    let image := relativeGramTangentSlice (relativeGramMixedDerivative S c h) t
    ∃ e : piece ≃ₜ image, ∀ g : piece,
      (e g).val = (relativeGramMixed S c h (J g.val.val)).1 := by
  dsimp only
  let P := {g : G | J g.val ∈ closedBall c t}
  let T := relativeGramTangentSlice (relativeGramMixedDerivative S c h) t
  let f := relativeGramMixed S c h
  let coord (g : G) := (f (J g.val)).1
  have hZero (g : G) : f (J g.val) = (coord g, (0 : V)) := by
    apply Prod.ext
    · rfl
    · funext q
      change ((J g.val).transpose * S * J g.val - S) q.val.1 q.val.2 = 0
      rw [relativeGramCentre_gram K L g, sub_self] <;> rfl
  have hMaps : MapsTo coord P T := by
    intro g hg
    change (coord g, (0 : V)) ∈ relativeGramMixedDerivative S c h '' closedBall 0 t
    rw [← hZero g]
    exact hBij.mapsTo hg
  have hInj : InjOn coord P := by
    intro g hg g' hg' he
    have hf : f (J g.val) = f (J g'.val) := by
      exact (hZero g).trans
        ((congrArg (fun w => (w, (0 : V))) he).trans (hZero g').symm)
    have hJ := hBij.injOn hg hg' hf
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun X : M => X i j) hJ)
  have hSurj : SurjOn coord P T := by
    intro w hw
    obtain ⟨X, hX, hFX⟩ := hBij.surjOn
      (show (w, (0 : V)) ∈ relativeGramMixedDerivative S c h '' closedBall 0 t from hw)
    obtain ⟨Y, -, hY⟩ := hIntegral hX
    change J Y = X at hY
    subst X
    have hy₀ : (f (J Y)).2 = 0 := congrArg Prod.snd hFX
    let g : G := ⟨Y, integral_gram_of_zeroSlice K L Y c h hy₀⟩
    exact ⟨g, hX, congrArg Prod.fst hFX⟩
  let e : P ≃ T := Set.BijOn.equiv coord ⟨hMaps, hInj, hSurj⟩
  letI relativeZeroChartGroupCompact := relativeGramIsometry_compactSpace K L
  have hP : IsClosed P :=
    isClosed_closedBall.preimage (relativeGramIsometry_continuous_embedding K L)
  letI relativeZeroChartPieceCompact : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  have hCoord : Continuous coord :=
    ((relativeGramMixed_continuous S c h).comp (relativeGramIsometry_continuous_embedding K L)).fst
  have he : Continuous e := (hCoord.comp continuous_subtype_val).subtype_mk _
  exact ⟨he.homeoOfEquivCompactToT2, fun _ => rfl⟩

end LocalDensityMass.Manuscript.Section08
