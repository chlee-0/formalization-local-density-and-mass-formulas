import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.StageDefectDescent
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalDefectCoboundary

/-! # The stage defect on `D(X)` and its crossed correction (background for Milne 17.61)

The `Ga` group is the same
`AdditiveGroupScheme.groupObject k`; `character χ` is diagonal defect coboundary's same `DiagonalDefect.character`.

Setting. `X` a commutative group, one universe `u`. `D(X) = affine k[X]` (`MonoidAlgebra k X`)
carries its GIVEN `GrpObj`, with the additive extension point data premise `hΔ`: the extracted comultiplication is the
group-like one.

* `character_mul_affine`, `character_mul`: with `hΔ`, the character is multiplicative,
 `χ(h h') = χ(h) χ(h')`, first on affine points (convolution), then on every scheme test through
 the universal point of `D(X) ⊗ D(X)`. This is twisted defect descent/stage defect descent's premise `hw` for `w = character χ`.
* `character_mul_inv`: `χ(h) χ⁻¹(h) = 1` on every scheme test (no `hΔ`).
* `character_one`: with `hΔ`, `χ(1) = 1` on every scheme test (an idempotent unit).
* `correction_one`, `correction_kernel`: for diagonal defect coboundary's crossed correction `σ' = σ - γ ∘ p`, no FF:
 `σ'(1) = 0` and, with `hs` along the whole kernel square, `n ≫ σ' = j`.
* `exists_stage_crossed`: for pullback extension's stage `object q s` with `R = k[X]` (the GIVEN `GrpObj`, `hΔ`),
 `q` flat and surjective, and twisted defect descent's conjugation law `hconj` for `w = character χ`: stage defect descent's same
 `c₀` (both laws) and same descended `c` (relation and right 2-cocycle law), and
 `σ' = DiagonalDefect.correction c ps (pt c₀)` satisfies on every scheme test the right crossed
 law with weight `χ ∘ ps`, the translation law along `ns` with `j`, `σ'(1) = 0`, and
 `ns ≫ σ' = j`. `hw` is not a premise. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StageDiagonal

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaStageDiagonal {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {X : Type u} [CommGroup X]

/-- The monoid structure underlying the commutative group X. -/
local instance (priority := 10000) monoidOfCommGroupStageDiagonal : Monoid X :=
  CommMonoid.toMonoid

section Character

variable {k : Type u} [CommRing k]

/-- **`χ(h) χ⁻¹(h) = 1`** on every scheme test. -/
theorem character_mul_inv {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (χ : X) :
    TwistedDefect.val (h ≫ DiagonalDefect.character χ) *
      TwistedDefect.val (h ≫ DiagonalDefect.character χ⁻¹) = 1 := by
  rw [TwistedDefect.val_comp, TwistedDefect.val_comp, ← map_mul, DiagonalDefect.val_affine,
    DiagonalDefect.val_affine, ← map_mul, DiagonalDefect.character, DiagonalDefect.character,
    OverGaExtension.gaVal_gaPt, OverGaExtension.gaVal_gaPt, ← map_mul, mul_inv_cancel, map_one,
    map_one, map_one]

variable [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))

include hΔ in
/-- **The character is multiplicative on affine points** (convolution). -/
theorem character_mul_affine (χ : X) {A : Type u} [CommRing A] [Algebra k A]
    (g g' : MonoidAlgebra k X →ₐ[k] A) :
    OverGaExtension.gaVal ((affineMap g * affineMap g') ≫ DiagonalDefect.character χ) =
      OverGaExtension.gaVal (affineMap g ≫ DiagonalDefect.character χ) *
        OverGaExtension.gaVal (affineMap g' ≫ DiagonalDefect.character χ) := by
  have hm := DiagonalDefect.mul_affineMap hΔ (WithConv.toConv g) (WithConv.toConv g')
  simp only at hm
  rw [hm, DiagonalDefect.gaVal_character, DiagonalDefect.gaVal_character,
    DiagonalDefect.gaVal_character, convMul_of]

include hΔ in
/-- **The character is multiplicative on every scheme test** (twisted defect descent/`hw` for
`w = character χ`). -/
theorem character_mul (χ : X) (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h h' : Y ⟶ affine (A := k) (MonoidAlgebra k X)) :
    TwistedDefect.val ((h * h') ≫ DiagonalDefect.character χ) =
      TwistedDefect.val (h ≫ DiagonalDefect.character χ) *
        TwistedDefect.val (h' ≫ DiagonalDefect.character χ) := by
  let H := affine (A := k) (MonoidAlgebra k X)
  have : IsAffine H.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
  have : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  let φ := (ComponentAffine.globalIso (H ⊗ H)).inv
  have key : TwistedDefect.val (((φ ≫ fst H H) * (φ ≫ snd H H)) ≫ DiagonalDefect.character χ) =
      TwistedDefect.val ((φ ≫ fst H H) ≫ DiagonalDefect.character χ) *
        TwistedDefect.val ((φ ≫ snd H H) ≫ DiagonalDefect.character χ) := by
    rw [← affineMap_coordinates _ (φ ≫ fst H H), ← affineMap_coordinates _ (φ ≫ snd H H)]
    simp only [DiagonalDefect.val_affine]
    rw [character_mul_affine hΔ, map_mul]
  have hc : (fst H H * snd H H) ≫ DiagonalDefect.character χ =
      TwistedDefect.pt (H ⊗ H) (TwistedDefect.val (fst H H ≫ DiagonalDefect.character χ) *
        TwistedDefect.val (snd H H ≫ DiagonalDefect.character χ)) := by
    rw [← cancel_epi φ]
    apply TwistedDefect.val_injective
    rw [TwistedDefect.val_comp φ (TwistedDefect.pt _ _), TwistedDefect.val_pt, map_mul,
      ← TwistedDefect.val_comp, ← TwistedDefect.val_comp]
    simp only [← Category.assoc, MonObj.comp_mul]
    exact key
  have hl : h * h' = lift h h' ≫ (fst H H * snd H H) := by
    rw [MonObj.comp_mul, lift_fst, lift_snd]
  rw [hl, Category.assoc, hc, TwistedDefect.val_comp, TwistedDefect.val_pt, map_mul,
    ← TwistedDefect.val_comp, ← TwistedDefect.val_comp]
  simp only [← Category.assoc, H, lift_fst, lift_snd]

include hΔ in
/-- **`χ(1) = 1`** on every scheme test. -/
theorem character_one (χ : X) (Y : Over (NaiveOrthogonal.Base (A := k))) :
    TwistedDefect.val ((1 : Y ⟶ affine (A := k) (MonoidAlgebra k X)) ≫
      DiagonalDefect.character χ) = 1 := by
  have hm := character_mul hΔ χ Y 1 1
  rw [mul_one] at hm
  have hu := character_mul_inv (1 : Y ⟶ affine (A := k) (MonoidAlgebra k X)) χ
  linear_combination
    (-TwistedDefect.val ((1 : Y ⟶ affine (A := k) (MonoidAlgebra k X)) ≫
      DiagonalDefect.character χ⁻¹)) * hm +
    (1 - TwistedDefect.val ((1 : Y ⟶ affine (A := k) (MonoidAlgebra k X)) ≫
      DiagonalDefect.character χ)) * hu

end Character

section Correction

variable {k : Type u} [CommRing k] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))
  (c : affine (A := k) (MonoidAlgebra k X) ⊗ affine (A := k) (MonoidAlgebra k X) ⟶
    AdditiveGroupScheme.object k)
  (χ : X)
  (hcoc : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h₁ h₂ h₃ : Y ⟶ affine (A := k) (MonoidAlgebra k X)),
    TwistedDefect.val (h₃ ≫ DiagonalDefect.character χ) * TwistedDefect.val (lift h₁ h₂ ≫ c) -
        TwistedDefect.val (lift h₁ (h₂ * h₃) ≫ c) + TwistedDefect.val (lift (h₁ * h₂) h₃ ≫ c) -
          TwistedDefect.val (lift h₂ h₃ ≫ c) = 0)
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (σ : E ⟶ AdditiveGroupScheme.object k)
  (hrel : (p ⊗ₘ p) ≫ c = TwistedDefect.map p σ (DiagonalDefect.character χ))

theorem val_one (Y : Over (NaiveOrthogonal.Base (A := k))) :
    TwistedDefect.val (1 : Y ⟶ AdditiveGroupScheme.object k) = 0 := by
  have h := TwistedDefect.val_mul (1 : Y ⟶ AdditiveGroupScheme.object k) 1
  rw [mul_one] at h
  linear_combination -h

include hΔ hcoc hrel in
/-- **`σ'(1) = 0`** on every scheme test. -/
theorem correction_one (Y : Over (NaiveOrthogonal.Base (A := k))) :
    (1 : Y ⟶ E) ≫ DiagonalDefect.correction c p σ = 1 := by
  have h := DiagonalDefect.crossed (hΔ := hΔ) (c := c) (χ := χ) (hcoc := hcoc) (p := p) (σ := σ)
    (hrel := hrel) (1 : Y ⟶ E) 1
  rw [mul_one] at h
  simp only [← Category.assoc, MonObj.one_comp] at h
  rw [character_one hΔ χ Y, one_mul] at h
  apply TwistedDefect.val_injective
  rw [val_one]
  linear_combination -h

include hΔ hcoc hrel in
/-- **`n ≫ σ' = j`** along the whole kernel square, from `hs`. -/
theorem correction_kernel {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
    (n : N ⟶ E) [IsMonHom n]
    (hk : IsPullback n (toUnit N) p η[affine (A := k) (MonoidAlgebra k X)])
    (j : N ⟶ AdditiveGroupScheme.object k)
    (hs : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j)) :
    n ≫ DiagonalDefect.correction c p σ = j := by
  have h := DiagonalDefect.correction_translate (c := c) (p := p) (σ := σ) n hk j hs
    (1 : N ⟶ E) (𝟙 N)
  rw [one_mul, Category.id_comp, Category.id_comp, correction_one hΔ c χ hcoc p σ hrel N,
    one_mul] at h
  exact h

end Correction

section Stage

variable {k : Type u} [Field k] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))
  (χ : X)
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  [IsAffine E.left] [IsAffine H.left]
  (q : E ⟶ H) [IsMonHom q] (s : affine (A := k) (MonoidAlgebra k X) ⟶ H) [IsMonHom s] [Mono s]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j]

/-- The group structure of the pulled-back extension (`ClosedGroupPreimage`). -/
local instance objectGroupStageDiagonal : GrpObj (SectionPullback.object q s) :=
  ClosedGroupPreimage.groupObject q s

include hΔ in
/-- **The stage defect on `D(X)` and its crossed correction**: stage defect descent's same `c₀` and `c` for
`w = character χ` (with `hw` discharged), and `σ' = correction c ps (pt c₀)` is right crossed
with weight `χ ∘ ps`, keeps the translation law along `ns`, vanishes at `1` and restricts to `j`. -/
theorem exists_stage_crossed [Flat q.left] [Surjective q.left]
    (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ SectionPullback.object q s)
      (a b : Y ⟶ N),
      b ≫ SectionPullback.ns q s n hk = e⁻¹ * ((a ≫ SectionPullback.ns q s n hk) * e) →
        TwistedDefect.val (b ≫ j) =
          TwistedDefect.val (e ≫ SectionPullback.ps q s ≫ DiagonalDefect.character χ) *
            TwistedDefect.val (a ≫ j)) :
    haveI := SectionPullback.object_isAffine (MonoidAlgebra k X) q s
    ∃ c₀ : NaiveOrthogonal.globalRing (SectionPullback.object q s),
      (∀ (T : Type u) [CommRing T] [Algebra k T]
        (e : affine (A := k) T ⟶ SectionPullback.object q s) (x : affine (A := k) T ⟶ N),
        coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
            ((e * (x ≫ SectionPullback.ns q s n hk)) ≫
              (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c₀ =
          coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
              (e ≫ (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c₀ +
            OverGaExtension.gaVal (x ≫ j)) ∧
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ SectionPullback.object q s)
        (a : Y ⟶ N),
        (e * (a ≫ SectionPullback.ns q s n hk)) ≫ TwistedDefect.pt _ c₀ =
          (e ≫ TwistedDefect.pt _ c₀) * (a ≫ j)) ∧
      ∃ c : affine (A := k) (MonoidAlgebra k X) ⊗ affine (A := k) (MonoidAlgebra k X) ⟶
          AdditiveGroupScheme.object k,
        (SectionPullback.ps q s ⊗ₘ SectionPullback.ps q s) ≫ c =
            TwistedDefect.map (SectionPullback.ps q s) (TwistedDefect.pt _ c₀)
              (DiagonalDefect.character χ) ∧
          (∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
            (h₁ h₂ h₃ : Y ⟶ affine (A := k) (MonoidAlgebra k X)),
            TwistedDefect.val (h₃ ≫ DiagonalDefect.character χ) *
                TwistedDefect.val (lift h₁ h₂ ≫ c) -
              TwistedDefect.val (lift h₁ (h₂ * h₃) ≫ c) +
              TwistedDefect.val (lift (h₁ * h₂) h₃ ≫ c) -
              TwistedDefect.val (lift h₂ h₃ ≫ c) = 0) ∧
          (∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
            (e₁ e₂ : Y ⟶ SectionPullback.object q s),
            TwistedDefect.val ((e₁ * e₂) ≫
                DiagonalDefect.correction c (SectionPullback.ps q s) (TwistedDefect.pt _ c₀)) =
              TwistedDefect.val (e₂ ≫ SectionPullback.ps q s ≫ DiagonalDefect.character χ) *
                  TwistedDefect.val (e₁ ≫
                    DiagonalDefect.correction c (SectionPullback.ps q s) (TwistedDefect.pt _ c₀)) +
                TwistedDefect.val (e₂ ≫
                  DiagonalDefect.correction c (SectionPullback.ps q s) (TwistedDefect.pt _ c₀))) ∧
          (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ SectionPullback.object q s)
            (a : Y ⟶ N),
            (e * (a ≫ SectionPullback.ns q s n hk)) ≫
                DiagonalDefect.correction c (SectionPullback.ps q s) (TwistedDefect.pt _ c₀) =
              (e ≫ DiagonalDefect.correction c (SectionPullback.ps q s)
                (TwistedDefect.pt _ c₀)) * (a ≫ j)) ∧
          (∀ (Y : Over (NaiveOrthogonal.Base (A := k))),
            (1 : Y ⟶ SectionPullback.object q s) ≫
              DiagonalDefect.correction c (SectionPullback.ps q s) (TwistedDefect.pt _ c₀) = 1) ∧
          SectionPullback.ns q s n hk ≫
              DiagonalDefect.correction c (SectionPullback.ps q s) (TwistedDefect.pt _ c₀) =
            j := by
  have := SectionPullback.object_isAffine (MonoidAlgebra k X) q s
  have := SectionPullback.ps_isMonHom q s
  have := SectionPullback.ns_isMonHom q s n hk
  obtain ⟨c₀, hc₀, hσ, c, hc, hcoc⟩ := StageDefect.exists_stage_defect (MonoidAlgebra k X) q s n hk
    j (DiagonalDefect.character χ) hconj (fun Y h h' => character_mul hΔ χ Y h h')
  refine ⟨c₀, hc₀, hσ, c, hc, hcoc, fun Y e₁ e₂ => ?_, fun Y e a => ?_, fun Y => ?_, ?_⟩
  · exact DiagonalDefect.crossed (hΔ := hΔ) (c := c) (χ := χ) (hcoc := hcoc)
      (p := SectionPullback.ps q s) (σ := TwistedDefect.pt _ c₀) (hrel := hc) e₁ e₂
  · exact DiagonalDefect.correction_translate (c := c) (p := SectionPullback.ps q s)
      (σ := TwistedDefect.pt _ c₀) (SectionPullback.ns q s n hk)
      (SectionPullback.ns_isPullback q s n hk) j hσ e a
  · exact correction_one hΔ c χ hcoc (SectionPullback.ps q s) (TwistedDefect.pt _ c₀) hc Y
  · exact correction_kernel hΔ c χ hcoc (SectionPullback.ps q s) (TwistedDefect.pt _ c₀) hc
      (SectionPullback.ns q s n hk) (SectionPullback.ns_isPullback q s n hk) j hσ

end Stage

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StageDiagonal
