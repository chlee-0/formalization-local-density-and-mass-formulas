import LocalDensityMass.Geometry.Components.OddComponents.TwistLeftCoaction
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Flat

/-! Descent of the left coaction to the coordinate ring of the twist
P = Spec (latticeTwistDescendedRing D L t m τ) in `lem:auxiliary-plane-twist`.

Let O be the coordinate ring of an affine A-group, r an A-point, B = TwistRing τ,
ι = σ ⊗ ρ_r and S = (B ⊗[A] O)^ι. `SourceTwistLeftCoaction` gives the base-changed left
coaction c : B ⊗[A] O → O ⊗[A] (B ⊗[A] O) with (id_O ⊗ ι)(c s) = c s for every s ∈ S.
* If O is flat over A, the inclusion O ⊗[A] S → O ⊗[A] (B ⊗[A] O) is injective
 (`twistDescendedInclusion_injective`), and every (id_O ⊗ ι)-fixed element lies in its range
 (`mem_range_twistDescendedInclusion_of_fixed`), by exactness of O ⊗[A] - on
 0 → S → B ⊗[A] O → B ⊗[A] O (the last map ι - id).
* Hence c restricts to an A-algebra map `twistDescendedCoaction` : S → O ⊗[A] S with
 inclusion ∘ (descended coaction) = c on S (`twistDescendedInclusion_coaction`), and it is the
 unique such map (`twistDescendedCoaction_unique`).
Source instance: for the same integral-model stage of M at a terminal stage hm (smooth, hence
flat) and the same integral lift R, there is a unique descended left coaction on the same
latticeTwistDescendedRing (`twistLeftCoaction_descends`). -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

section Generic
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)

/-- `map id f` on O ⊗[A] - agrees pointwise with `lTensor` of the underlying linear map. -/
theorem tensorMapId_apply_eq_lTensor {N P : Type u} [CommRing N] [CommRing P]
    [Algebra A N] [Algebra A P] (f : N →ₐ[A] P) (z : O ⊗[A] N) :
    Algebra.TensorProduct.map (AlgHom.id A O) f z = (f.toLinearMap.lTensor O) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a n => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The inclusion O ⊗[A] S → O ⊗[A] (B ⊗[A] O). -/
def twistDescendedInclusion :
    O ⊗[A] twistDescendedRing O r τ →ₐ[A] O ⊗[A] (TwistRing τ ⊗[A] O) :=
  Algebra.TensorProduct.map (AlgHom.id A O) (twistDescendedRing O r τ).val

/-- For flat O, the inclusion O ⊗[A] S → O ⊗[A] (B ⊗[A] O) is injective. -/
theorem twistDescendedInclusion_injective [Module.Flat A O] :
    Function.Injective (twistDescendedInclusion O r τ) := by
  intro x y hxy
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := O)
    (twistDescendedRing O r τ).val.toLinearMap Subtype.val_injective
  rw [← tensorMapId_apply_eq_lTensor, ← tensorMapId_apply_eq_lTensor]
  exact hxy

/-- The A-linear map ι - id on B ⊗[A] O. -/
def twistActionSubId : TwistRing τ ⊗[A] O →ₗ[A] TwistRing τ ⊗[A] O :=
  (twistCoordinateAction O r τ).toLinearMap - LinearMap.id

/-- 0 → S → B ⊗[A] O → B ⊗[A] O (last map ι - id) is exact. -/
theorem twistDescended_exact :
    Function.Exact (twistDescendedRing O r τ).val.toLinearMap (twistActionSubId O r τ) := by
  intro y
  constructor
  · intro hy
    have hy' : twistCoordinateAction O r τ y = y := by
      have := hy
      simp only [twistActionSubId, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
        LinearMap.id_apply, sub_eq_zero] at this
      exact this
    exact ⟨⟨y, (mem_twistFixed _ y).mpr hy'⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    simp only [twistActionSubId, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact (mem_twistFixed _ _).mp s.2

/-- For flat O, every (id_O ⊗ ι)-fixed element of O ⊗[A] (B ⊗[A] O) comes from O ⊗[A] S. -/
theorem mem_range_twistDescendedInclusion_of_fixed [Module.Flat A O]
    (z : O ⊗[A] (TwistRing τ ⊗[A] O))
    (hz : Algebra.TensorProduct.map (AlgHom.id A O) (twistCoordinateAction O r τ) z = z) :
    z ∈ (twistDescendedInclusion O r τ).range := by
  have hex := Module.Flat.lTensor_exact O (twistDescended_exact O r τ)
  have h0 : (twistActionSubId O r τ).lTensor O z = 0 := by
    rw [twistActionSubId, LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply,
      LinearMap.id_apply, ← tensorMapId_apply_eq_lTensor, hz, sub_self]
  obtain ⟨t, ht⟩ := (hex z).mp h0
  exact ⟨t, (tensorMapId_apply_eq_lTensor O _ t).trans ht⟩

/-- The left coaction of every element of S lies in the range of O ⊗[A] S. -/
theorem twistLeftCoaction_mem_range [Module.Flat A O] (s : twistDescendedRing O r τ) :
    twistLeftCoaction O τ (s : TwistRing τ ⊗[A] O) ∈ (twistDescendedInclusion O r τ).range :=
  mem_range_twistDescendedInclusion_of_fixed O r τ _ (twistLeftCoaction_descended O r τ s)

/-- The descended left coaction S → O ⊗[A] S. -/
def twistDescendedCoaction [Module.Flat A O] :
    twistDescendedRing O r τ →ₐ[A] O ⊗[A] twistDescendedRing O r τ :=
  (AlgEquiv.ofInjective (twistDescendedInclusion O r τ)
      (twistDescendedInclusion_injective O r τ)).symm.toAlgHom.comp
    (AlgHom.codRestrict ((twistLeftCoaction O τ).comp (twistDescendedRing O r τ).val) _
      (fun s => twistLeftCoaction_mem_range O r τ s))

/-- **Descent.** Including the descended coaction recovers the left coaction on S. -/
theorem twistDescendedInclusion_coaction [Module.Flat A O] (s : twistDescendedRing O r τ) :
    twistDescendedInclusion O r τ (twistDescendedCoaction O r τ s) =
      twistLeftCoaction O τ (s : TwistRing τ ⊗[A] O) := by
  have hf := twistDescendedInclusion_injective O r τ
  change twistDescendedInclusion O r τ ((AlgEquiv.ofInjective _ hf).symm
      ⟨twistLeftCoaction O τ (s : TwistRing τ ⊗[A] O), twistLeftCoaction_mem_range O r τ s⟩) = _
  rw [← AlgEquiv.ofInjective_apply _ hf, AlgEquiv.apply_symm_apply]

/-- The descended coaction is the unique A-algebra map with that property. -/
theorem twistDescendedCoaction_unique [Module.Flat A O]
    (φ : twistDescendedRing O r τ →ₐ[A] O ⊗[A] twistDescendedRing O r τ)
    (h : ∀ s, twistDescendedInclusion O r τ (φ s) =
      twistLeftCoaction O τ (s : TwistRing τ ⊗[A] O)) :
    φ = twistDescendedCoaction O r τ :=
  AlgHom.ext fun s => twistDescendedInclusion_injective O r τ
    ((h s).trans (twistDescendedInclusion_coaction O r τ s).symm)

end Generic

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

/-- At a terminal stage hm, the same integral-model stage is smooth, hence flat, and the left
coaction descends uniquely to the same descended ring S (P = Spec S). -/
theorem twistLeftCoaction_descends
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m) :
    ∃! φ : latticeTwistDescendedRing D L t m τ →ₐ[A]
        ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier ⊗[A]
          latticeTwistDescendedRing D L t m τ,
      ∀ s, twistDescendedInclusion _ (twistInvolutionIntegralLift D L t m) τ (φ s) =
        twistLeftCoaction ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier τ
          (s : TwistRing τ ⊗[A]
            ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) := by
  haveI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
  exact ⟨twistDescendedCoaction _ (twistInvolutionIntegralLift D L t m) τ,
    twistDescendedInclusion_coaction _ (twistInvolutionIntegralLift D L t m) τ,
    fun φ hφ => twistDescendedCoaction_unique _ (twistInvolutionIntegralLift D L t m) τ φ hφ⟩

end Source

end LocalDensityMass.BasedLattice
