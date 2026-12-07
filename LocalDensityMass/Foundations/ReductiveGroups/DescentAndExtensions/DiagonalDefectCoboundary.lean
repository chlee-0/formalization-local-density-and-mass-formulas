import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TwistedDefectDescent
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalizableTwoCocyclePoints

/-! # The coboundary of the descended defect on `D(X)` (background for Milne 17.61)

Setting. `k` a commutative ring, `X` a commutative group, one universe `u`. `H = affine k[X]`
(`MonoidAlgebra k X`) carries its GIVEN `GrpObj`, with the additive extension point data premise `hΔ`: the extracted
comultiplication is the group-like one. `χ : X` and `character χ = gaPt (of χ) : H ⟶ Ga`.
`c : H ⊗ H ⟶ Ga` satisfies twisted defect descent's right 2-cocycle law `hcoc` on every scheme test.

* `mul_affineMap`, `conv_comm`: products of affine points of `H` are convolutions of their
 coordinates (`coordinates_mul`, `hΔ`); convolution of points is commutative.
* `cochain c`: `c` read at pointwise two-cocycle theorem's universal pair (swapped), `pairEval_cochain`: its value at a
 pair of points; `cochain_cocycle`: pointwise two-cocycle theorem's left twisted law on all points (from `hcoc` and
 commutativity).
* `coboundary_affine`, `coboundary_scheme`: with `γ = -twoCocycleSection (cochain c)` (pointwise two-cocycle theorem's
 same section), `c(h₁, h₂) = γ(h₁ h₂) - χ(h₂) γ(h₁) - γ(h₂)`, first on affine points, then on
 every scheme test through the universal point of `H ⊗ H`.
* `crossed`, `correction_translate`: for a group `E`, `p : E ⟶ H` and `σ : E ⟶ Ga` with twisted defect descent's
 relation `(p ⊗ₘ p) ≫ c = TwistedDefect.map p σ (character χ)`, the correction
 `σ' = σ * (p ≫ gaPt γ)⁻¹` satisfies the right crossed law `σ'(e₁ e₂) = χ(p e₂) σ'(e₁) + σ'(e₂)`
 on every scheme test; with `hs` for `n`, `j` and the whole kernel square it keeps
 `σ'(e · n(a)) = σ'(e) + j(a)`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DiagonalDefect

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaDiagonal {k : Type u} [CommRing k] : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {k : Type u} [CommRing k] {X : Type u} [CommGroup X]

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupDiagonal : Monoid X := CommMonoid.toMonoid

section Points

/-- Convolution of points of `D(X)` is commutative. -/
theorem conv_comm {A : Type u} [CommRing A] [Algebra k A]
    (g g' : WithConv (MonoidAlgebra k X →ₐ[k] A)) : (g * g').ofConv = (g' * g).ofConv := by
  refine MonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [← MonoidAlgebra.of_apply, convMul_of, convMul_of, mul_comm]

/-- The character `χ` as a regular function on `D(X)`. -/
def character (χ : X) : affine (A := k) (MonoidAlgebra k X) ⟶ AdditiveGroupScheme.object k :=
  OverGaExtension.gaPt (MonoidAlgebra.of k X χ)

theorem gaVal_character (χ : X) {A : Type u} [CommRing A] [Algebra k A]
    (g : MonoidAlgebra k X →ₐ[k] A) :
    OverGaExtension.gaVal (affineMap g ≫ character χ) = g (MonoidAlgebra.of k X χ) := by
  rw [character, OverGaExtension.gaPt_comp, OverGaExtension.gaVal_gaPt]

/-- The value of a `Ga` point on `affine A` is the image of its scalar value. -/
theorem val_affine {A : Type u} [CommRing A] [Algebra k A]
    (q : affine (A := k) A ⟶ AdditiveGroupScheme.object k) :
    TwistedDefect.val q = OverGaExtension.globalUnit A (OverGaExtension.gaVal q) :=
  OverGaExtension.schemePoints_eq q

variable [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))

include hΔ in
/-- **Products of affine points of `D(X)` are convolutions.** -/
theorem mul_affineMap {A : Type u} [CommRing A] [Algebra k A]
    (g g' : WithConv (MonoidAlgebra k X →ₐ[k] A)) :
    (affineMap g.ofConv * affineMap g'.ofConv :
        affine (A := k) A ⟶ affine (A := k) (MonoidAlgebra k X)) =
      affineMap (g * g').ofConv := by
  apply (coordinatesEquiv (A := k) (MonoidAlgebra k X)).injective
  change coordinates _ (affineMap g.ofConv * affineMap g'.ofConv) =
    coordinates _ (affineMap (g * g').ofConv)
  rw [coordinates_mul, coordinates_affineMap, coordinates_affineMap, coordinates_affineMap, hΔ,
    OverGaExtension.lift_comp_comul, WithConv.toConv_ofConv, WithConv.toConv_ofConv]

end Points

section Cochain

theorem pairEval_comp_fst {A : Type u} [CommRing A] [Algebra k A]
    (g g' : MonoidAlgebra k X →ₐ[k] A) : (pairEval g g').comp univPairFst = g := by
  refine MonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, univPairFst, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, pairEval_single, one_smul]
  change g (MonoidAlgebra.of k X x) * g' (MonoidAlgebra.of k X 1) = g (MonoidAlgebra.single x 1)
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def, map_one, mul_one]

theorem pairEval_comp_snd {A : Type u} [CommRing A] [Algebra k A]
    (g g' : MonoidAlgebra k X →ₐ[k] A) : (pairEval g g').comp univPairSnd = g' := by
  refine MonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, univPairSnd, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, pairEval_single, one_smul]
  change g (MonoidAlgebra.of k X 1) * g' (MonoidAlgebra.of k X x) = g' (MonoidAlgebra.single x 1)
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def, map_one, one_mul]

variable (c : affine (A := k) (MonoidAlgebra k X) ⊗ affine (A := k) (MonoidAlgebra k X) ⟶
  AdditiveGroupScheme.object k)

/-- The 2-cochain of `c`: `c` read at pointwise two-cocycle theorem's universal pair, swapped (`F(x, y) = c(y, x)`). -/
def cochain : MonoidAlgebra k (X × X) :=
  OverGaExtension.gaVal (lift (affineMap (univPairSnd (R := k) (X := X)))
    (affineMap (univPairFst (R := k) (X := X))) ≫ c)

/-- The value of the cochain at a pair of points is `c` at the swapped pair. -/
theorem pairEval_cochain {A : Type u} [CommRing A] [Algebra k A]
    (g g' : MonoidAlgebra k X →ₐ[k] A) :
    pairEval g g' (cochain c) = OverGaExtension.gaVal (lift (affineMap g') (affineMap g) ≫ c) := by
  have h1 : (affineMap g : affine (A := k) A ⟶ affine (A := k) (MonoidAlgebra k X)) =
      affineMap (pairEval g g') ≫ affineMap univPairFst := by
    rw [← affineMap_comp, pairEval_comp_fst]
  have h2 : (affineMap g' : affine (A := k) A ⟶ affine (A := k) (MonoidAlgebra k X)) =
      affineMap (pairEval g g') ≫ affineMap univPairSnd := by
    rw [← affineMap_comp, pairEval_comp_snd]
  rw [h1, h2, ← comp_lift, Category.assoc,
    ← OverGaExtension.gaPt_gaVal (lift (affineMap (univPairSnd (R := k) (X := X)))
      (affineMap (univPairFst (R := k) (X := X))) ≫ c),
    OverGaExtension.gaPt_comp, OverGaExtension.gaVal_gaPt]
  rfl

variable [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))
  (χ : X)
  (hcoc : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h₁ h₂ h₃ : Y ⟶ affine (A := k) (MonoidAlgebra k X)),
    TwistedDefect.val (h₃ ≫ character χ) * TwistedDefect.val (lift h₁ h₂ ≫ c) -
        TwistedDefect.val (lift h₁ (h₂ * h₃) ≫ c) + TwistedDefect.val (lift (h₁ * h₂) h₃ ≫ c) -
          TwistedDefect.val (lift h₂ h₃ ≫ c) = 0)

include hΔ hcoc in
/-- **The cochain satisfies pointwise two-cocycle theorem's LEFT twisted cocycle law on all points.** -/
theorem cochain_cocycle (A : Type u) [CommRing A] [Algebra k A]
    (g₁ g₂ g₃ : WithConv (MonoidAlgebra k X →ₐ[k] A)) :
    g₁.ofConv (MonoidAlgebra.of k X χ) * pairEval g₂.ofConv g₃.ofConv (cochain c) -
        pairEval (g₁ * g₂).ofConv g₃.ofConv (cochain c) +
          pairEval g₁.ofConv (g₂ * g₃).ofConv (cochain c) -
            pairEval g₁.ofConv g₂.ofConv (cochain c) = 0 := by
  have h := hcoc (affine (A := k) A) (affineMap g₃.ofConv) (affineMap g₂.ofConv)
    (affineMap g₁.ofConv)
  rw [mul_affineMap hΔ, mul_affineMap hΔ, conv_comm g₂ g₁, conv_comm g₃ g₂] at h
  apply OverGaExtension.globalUnit_injective (k := k)
  rw [map_zero, ← h, pairEval_cochain, pairEval_cochain, pairEval_cochain, pairEval_cochain,
    ← gaVal_character χ g₁.ofConv]
  simp only [map_sub, map_add, map_mul, val_affine]

/-- The coboundary coefficient `γ = -twoCocycleSection (cochain c)` (pointwise two-cocycle theorem's same section). -/
def gamma : MonoidAlgebra k X := -twoCocycleSection (cochain c)

include hΔ hcoc in
/-- **The coboundary on affine points**: `c(g₁, g₂) = γ(g₁ g₂) - χ(g₂) γ(g₁) - γ(g₂)`. -/
theorem coboundary_affine {A : Type u} [CommRing A] [Algebra k A]
    (g₁ g₂ : MonoidAlgebra k X →ₐ[k] A) :
    OverGaExtension.gaVal (lift (affineMap g₁) (affineMap g₂) ≫ c) =
      OverGaExtension.gaVal ((affineMap g₁ * affineMap g₂) ≫ OverGaExtension.gaPt (gamma c)) -
        OverGaExtension.gaVal (affineMap g₂ ≫ character χ) *
          OverGaExtension.gaVal (affineMap g₁ ≫ OverGaExtension.gaPt (gamma c)) -
        OverGaExtension.gaVal (affineMap g₂ ≫ OverGaExtension.gaPt (gamma c)) := by
  have h := pairEval_eq_coboundary_of_points χ (cochain c) (cochain_cocycle c hΔ χ hcoc) A
    (WithConv.toConv g₂) (WithConv.toConv g₁)
  simp only at h
  have hm := mul_affineMap hΔ (WithConv.toConv g₁) (WithConv.toConv g₂)
  simp only at hm
  rw [hm, conv_comm, OverGaExtension.gaPt_comp, OverGaExtension.gaPt_comp,
    OverGaExtension.gaPt_comp, OverGaExtension.gaVal_gaPt, OverGaExtension.gaVal_gaPt,
    OverGaExtension.gaVal_gaPt, gaVal_character, gamma, map_neg, map_neg, map_neg,
    ← pairEval_cochain, h]
  ring

include hΔ hcoc in
/-- **The coboundary on every scheme test** `h₁ h₂ : Y ⟶ D(X)`. -/
theorem coboundary_scheme (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h₁ h₂ : Y ⟶ affine (A := k) (MonoidAlgebra k X)) :
    TwistedDefect.val (lift h₁ h₂ ≫ c) =
      TwistedDefect.val ((h₁ * h₂) ≫ OverGaExtension.gaPt (gamma c)) -
        TwistedDefect.val (h₂ ≫ character χ) *
          TwistedDefect.val (h₁ ≫ OverGaExtension.gaPt (gamma c)) -
        TwistedDefect.val (h₂ ≫ OverGaExtension.gaPt (gamma c)) := by
  let H := affine (A := k) (MonoidAlgebra k X)
  have : IsAffine H.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
  have : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  let Γ := OverGaExtension.gaPt (k := k) (gamma c)
  let EU : NaiveOrthogonal.globalRing (H ⊗ H) :=
    TwistedDefect.val ((fst H H * snd H H) ≫ Γ) -
      TwistedDefect.val (snd H H ≫ character χ) * TwistedDefect.val (fst H H ≫ Γ) -
        TwistedDefect.val (snd H H ≫ Γ)
  let φ := (ComponentAffine.globalIso (H ⊗ H)).inv
  have key : TwistedDefect.val (lift (φ ≫ fst H H) (φ ≫ snd H H) ≫ c) =
      TwistedDefect.val (((φ ≫ fst H H) * (φ ≫ snd H H)) ≫ Γ) -
        TwistedDefect.val ((φ ≫ snd H H) ≫ character χ) *
          TwistedDefect.val ((φ ≫ fst H H) ≫ Γ) - TwistedDefect.val ((φ ≫ snd H H) ≫ Γ) := by
    rw [← affineMap_coordinates _ (φ ≫ fst H H), ← affineMap_coordinates _ (φ ≫ snd H H)]
    simp only [val_affine]
    rw [coboundary_affine c hΔ χ hcoc]
    simp only [map_sub, map_mul, Γ]
  have hφ : lift (φ ≫ fst H H) (φ ≫ snd H H) = φ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst, lift_snd]
  have hc : c = TwistedDefect.pt (H ⊗ H) EU := by
    rw [← cancel_epi φ]
    apply TwistedDefect.val_injective
    rw [TwistedDefect.val_comp φ (TwistedDefect.pt (H ⊗ H) EU), TwistedDefect.val_pt, ← hφ, key]
    simp only [EU, map_sub, map_mul, ← TwistedDefect.val_comp, ← Category.assoc, MonObj.comp_mul,
      H, lift_fst, lift_snd]
  conv_lhs => rw [hc, TwistedDefect.val_comp, TwistedDefect.val_pt]
  simp only [EU, map_sub, map_mul, ← TwistedDefect.val_comp, ← Category.assoc, MonObj.comp_mul,
    H, lift_fst, lift_snd, Γ]

end Cochain

section Crossed

variable [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))
  (c : affine (A := k) (MonoidAlgebra k X) ⊗ affine (A := k) (MonoidAlgebra k X) ⟶
    AdditiveGroupScheme.object k)
  (χ : X)
  (hcoc : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h₁ h₂ h₃ : Y ⟶ affine (A := k) (MonoidAlgebra k X)),
    TwistedDefect.val (h₃ ≫ character χ) * TwistedDefect.val (lift h₁ h₂ ≫ c) -
        TwistedDefect.val (lift h₁ (h₂ * h₃) ≫ c) + TwistedDefect.val (lift (h₁ * h₂) h₃ ≫ c) -
          TwistedDefect.val (lift h₂ h₃ ≫ c) = 0)
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (σ : E ⟶ AdditiveGroupScheme.object k)
  (hrel : (p ⊗ₘ p) ≫ c = TwistedDefect.map p σ (character χ))

theorem val_inv {Y : Over (NaiveOrthogonal.Base (A := k))}
    (q : Y ⟶ AdditiveGroupScheme.object k) : TwistedDefect.val q⁻¹ = -TwistedDefect.val q :=
  AdditiveGroupScheme.schemePoints_inv k Y q

/-- The corrected coordinate `σ' = σ - γ ∘ p`. -/
def correction : E ⟶ AdditiveGroupScheme.object k :=
  σ * (p ≫ OverGaExtension.gaPt (gamma c))⁻¹

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj E] [IsMonHom p] in
theorem val_correction {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) :
    TwistedDefect.val (e ≫ correction c p σ) =
      TwistedDefect.val (e ≫ σ) - TwistedDefect.val (e ≫ p ≫ OverGaExtension.gaPt (gamma c)) := by
  rw [correction, MonObj.comp_mul, GrpObj.comp_inv, TwistedDefect.val_mul, val_inv, sub_eq_add_neg]

include hΔ hcoc hrel in
/-- **The right crossed law of the correction on every scheme test.** -/
theorem crossed {Y : Over (NaiveOrthogonal.Base (A := k))} (e₁ e₂ : Y ⟶ E) :
    TwistedDefect.val ((e₁ * e₂) ≫ correction c p σ) =
      TwistedDefect.val (e₂ ≫ p ≫ character χ) * TwistedDefect.val (e₁ ≫ correction c p σ) +
        TwistedDefect.val (e₂ ≫ correction c p σ) := by
  have h1 := coboundary_scheme c hΔ χ hcoc Y (e₁ ≫ p) (e₂ ≫ p)
  rw [TwistedDefect.pullback_value p σ (character χ) c hrel, TwistedDefect.val_point,
    ← MonObj.mul_comp] at h1
  rw [val_correction, val_correction, val_correction]
  simp only [Category.assoc] at h1
  linear_combination h1

/-- The correction keeps the translation law along the whole kernel. -/
theorem correction_translate {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
    (n : N ⟶ E) [IsMonHom n]
    (hk : IsPullback n (toUnit N) p η[affine (A := k) (MonoidAlgebra k X)])
    (j : N ⟶ AdditiveGroupScheme.object k)
    (hs : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j))
    {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) (a : Y ⟶ N) :
    (e * (a ≫ n)) ≫ correction c p σ = (e ≫ correction c p σ) * (a ≫ j) := by
  have hp : (e * (a ≫ n)) ≫ p = e ≫ p := by
    rw [MonObj.mul_comp, KernelDifference.kernel_comp p n hk a, mul_one]
  apply TwistedDefect.val_injective
  rw [TwistedDefect.val_mul, val_correction, val_correction, hs, TwistedDefect.val_mul,
    ← Category.assoc, hp, Category.assoc]
  ring

end Crossed

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DiagonalDefect
