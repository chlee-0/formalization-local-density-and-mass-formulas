import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.AmbientMixedGram
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverPieces

/-! The corrected mixed chart and its differential along the Gram fibre. -/

noncomputable section

open Filter Set
open scoped Matrix.Norms.Elementwise Topology

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension GramTubeSupport LocalDensity.GramMapDifferential

local instance actualJetPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance actualJetNormed : NontriviallyNormedField K := normedFieldStructure K
local instance actualJetComplete : CompleteSpace K := complete_field K
local instance actualJetCharZero : CharZero K := charZero K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "G" => RelativeGramIsometryPoints K L
local notation "S" => RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K)) L.gram
local notation "c[" g "]" => choRelativeCoverCentre K L g
local notation "B[" g "]" => choRelativeCoverDerivative K L g
local notation "raw[" g "]" => choRelativeCoverMixed K L g

local instance actualJetMatrixComplete : CompleteSpace M :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → K))

/-- The tangent coordinate is the linear part of the uncorrected chart. -/
def chartTangent (g : G) : M →L[K] W :=
  (ContinuousLinearMap.fst K W U).comp B[g].toContinuousLinearMap

/-- The ambient tangent coordinate is evaluated on the projected isometry. -/
def chartMixed (g : G) : M → W × U :=
  choGramMixed K S c[g] (chartTangent K L g)

theorem chartMixed_eq_on_gram (g : G) {X : M} (hX : gramError S X = 0) :
    chartMixed K L g X = raw[g] X := by
  apply Prod.ext
  · change chartTangent K L g (choGramProjection K S X) -
      chartTangent K L g c[g] = chartTangent K L g (X - c[g])
    rw [choGramProjection_at_centre K S X hX, map_sub]
  · rfl

private theorem rawStrict (g : G) :
    HasStrictFDerivAt raw[g] B[g].toContinuousLinearMap c[g] :=
  relativeGramMixed_strictDerivative S c[g] (relativeGramCentre_normal_det_isUnit K L g)
    (congrArg (RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K))) L.gram_symmetric.eq)

private theorem rawZero (g : G) : raw[g] c[g] = 0 :=
  relativeGramMixed_center S c[g] (relativeGramCentre_normal_det_isUnit K L g)
    (relativeGramCentre_gram K L g)

private theorem upper_error_zero (X : M) (g : G) (hX : (raw[g] X).2 = 0) :
    gramError S X = 0 := by
  have hS : Matrix.IsSymm S :=
    congrArg (RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K))) L.gram_symmetric.eq
  have hE : (gramError S X).IsSymm := by
    simp only [Matrix.IsSymm, gramError, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]
  have hz (a b : Fin n) (hab : a ≤ b) : gramError S X a b = 0 :=
    congrFun hX ⟨(a, b), hab⟩
  ext a b
  change gramError S X a b = 0
  rcases le_total a b with hab | hba
  · exact hz a b hab
  · exact (congrFun (congrFun hE.eq b) a).trans (hz b a hba)

local notation "jet[" g "]" => choGramMixedJet K S c[g] (chartTangent K L g)

private theorem correctedStrict (g : G) :
    HasStrictFDerivAt (chartMixed K L g) jet[g] c[g] :=
  choGramMixed_strictDerivative K S c[g] _ _
    (sub_eq_zero.mpr (relativeGramCentre_gram K L g))
    (chartTangent K L g).hasStrictFDerivAt

set_option maxHeartbeats 500000 in
private theorem jet_on_tangent (g : G) (w : W) : jet[g] (B[g].symm (w, 0)) = (w, 0) := by
  let f := raw[g]
  let h := rawStrict K L g
  let inv := h.localInverse f B[g] c[g]
  let inl := ContinuousLinearMap.inl K W U
  have hz : f c[g] = 0 := rawZero K L g
  have hInv : HasStrictFDerivAt inv B[g].symm.toContinuousLinearMap (0 : W × U) :=
    hz ▸ h.to_localInverse
  have hAt : inv (inl 0) = c[g] := by
    rw [map_zero, ← hz]
    exact h.localInverse_apply_image
  have hRight : ∀ᶠ z in 𝓝 (0 : W × U), f (inv z) = z :=
    hz ▸ h.eventually_right_inverse
  have hNear : Tendsto (fun x : W => inl x) (𝓝 0) (𝓝 (0 : W × U)) := by
    rw [← inl.map_zero]
    exact inl.continuous.continuousAt
  have hComp : (fun x : W => chartMixed K L g (inv (inl x))) =ᶠ[𝓝 0] inl := by
    filter_upwards [hNear.eventually hRight] with x hx
    have hX : gramError S (inv (inl x)) = 0 :=
      upper_error_zero K L _ g (congrArg Prod.snd hx)
    rw [chartMixed_eq_on_gram K L g hX]
    exact hx
  have hInv' : HasStrictFDerivAt inv B[g].symm.toContinuousLinearMap (inl 0) := by
    rwa [map_zero]
  have hJet : HasStrictFDerivAt (chartMixed K L g) jet[g] (inv (inl 0)) := by
    rw [hAt]
    exact correctedStrict K L g
  have hDer := hJet.comp (0 : W) (hInv'.comp (0 : W) inl.hasStrictFDerivAt)
  have hEq : jet[g].comp (B[g].symm.toContinuousLinearMap.comp inl) = inl :=
    (hDer.hasFDerivAt.congr_of_eventuallyEq hComp.symm).fderiv.symm.trans
      inl.hasFDerivAt.fderiv
  exact DFunLike.congr_fun hEq w

private theorem jet_normal (g : G) (X : M) : (jet[g] X).2 = (B[g] X).2 := by
  have hc := (correctedStrict K L g).snd.hasFDerivAt.fderiv
  have hb := (rawStrict K L g).snd.hasFDerivAt.fderiv
  exact DFunLike.congr_fun (hc.symm.trans hb) X

/-- The contribution of the normal coordinate to the corrected tangent jet. -/
def chartShear (g : G) : U →L[K] W :=
  (ContinuousLinearMap.fst K W U).comp
    (jet[g].comp (B[g].symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr K W U)))

section Shear

variable {F : Type*} [NontriviallyNormedField F]
  {V N : Type*} [NormedAddCommGroup V] [NormedSpace F V]
  [NormedAddCommGroup N] [NormedSpace F N]

/-- Addition of a linear function of the normal variable to the tangent variable. -/
def choTangentShear (σ : N →L[F] V) : (V × N) ≃L[F] (V × N) where
  toLinearEquiv :=
    { (((ContinuousLinearMap.fst F V N) + σ.comp (ContinuousLinearMap.snd F V N)).prod
          (ContinuousLinearMap.snd F V N)).toLinearMap with
      invFun := fun z => (z.1 - σ z.2, z.2)
      left_inv := fun z => by
        change (z.1 + σ z.2 - σ z.2, z.2) = z
        simp
      right_inv := fun z => by
        change (z.1 - σ z.2 + σ z.2, z.2) = z
        simp }
  continuous_toFun := ((ContinuousLinearMap.fst F V N +
    σ.comp (ContinuousLinearMap.snd F V N)).prod (ContinuousLinearMap.snd F V N)).continuous
  continuous_invFun := (continuous_fst.sub (σ.continuous.comp continuous_snd)).prodMk continuous_snd

@[simp] theorem choTangentShear_apply (σ : N →L[F] V) (z : V × N) :
    choTangentShear σ z = (z.1 + σ z.2, z.2) := rfl

@[simp] theorem choTangentShear_symm_apply (σ : N →L[F] V) (z : V × N) :
    (choTangentShear σ).symm z = (z.1 - σ z.2, z.2) := rfl

end Shear

/-- The corrected derivative is the raw derivative followed by a tangent shear. -/
def chartDerivative (g : G) : M ≃L[K] (W × U) :=
  B[g].trans (choTangentShear (chartShear K L g))

theorem chartDerivative_eq_jet (g : G) :
    (chartDerivative K L g).toContinuousLinearMap = jet[g] := by
  apply ContinuousLinearMap.ext
  intro X
  let z := B[g] X
  have hsplit : B[g].symm ((z.1, (0 : U)) + ((0 : W), z.2)) = X := by
    rw [show (z.1, (0 : U)) + ((0 : W), z.2) = z by simp, B[g].symm_apply_apply]
  have hsum := congrArg jet[g] hsplit
  rw [B[g].symm.map_add, (jet[g]).map_add, jet_on_tangent K L g] at hsum
  have hsnd : (jet[g] (B[g].symm ((0 : W), z.2))).2 = z.2 := by
    rw [jet_normal K L g, B[g].apply_symm_apply]
  change choTangentShear (chartShear K L g) z = jet[g] X
  rw [choTangentShear_apply, ← hsum]
  exact Prod.ext rfl (by change z.2 = 0 + _; rw [zero_add, hsnd])

end LocalDensityMass.Manuscript.Section08
