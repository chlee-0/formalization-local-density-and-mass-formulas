import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalizableCrossedHom
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalDefectCoboundary

/-! # `P ∘ σ'` descends to `D(X)` and is principal (background for Milne 17.61)

The `Ga` group is the same `AdditiveGroupScheme.groupObject k`; `character χ` is diagonal defect coboundary's same
`DiagonalDefect.character`.

Setting. `k` a commutative ring, `X` a commutative group, one universe `u`. `D(X) = affine k[X]`
with its GIVEN `GrpObj` and `hΔ`. A group `E` with an affine scheme, `p : E ⟶ D(X)` a group map,
a group `N`, `n : N ⟶ E` with the whole kernel square `hk`, a map `j : N ⟶ Ga`, and `σ : E ⟶ Ga`
with the right crossed law `hcr` (weight `χ ∘ p`) and the translation law `htr`
(`σ(e · n(a)) = σ(e) + j(a)`) on every scheme test: exactly stage diagonal correction's conclusions for its `σ'`.
`P : k[T]` is additive on every `k`-algebra (`hadd`, the form of `polynomial_additive`),
vanishes on `j` (`hjP`), and is covariant of degree `m` for the character values (`hcov`).

* `polyMap σ P = pt (aeval (val σ) P) : E ⟶ Ga`, `val_polyMap_comp`: its value at a point `e` is
 `P(σ(e))`.
* `polyMap_invariant`: `P ∘ σ` is invariant under the whole kernel (`hadd`, `hjP`).
* `exists_descent`, `descent_unique`: with `p` flat and surjective, there is a unique
 `g : D(X) ⟶ Ga` with `p ≫ g = polyMap σ P` (coordinate faithful flatness).
* `polyMap_crossed`: `P(σ(e₁ e₂)) = χ(p e₂)^m P(σ(e₁)) + P(σ(e₂))` on every scheme test.
* `descent_crossed`: the same right crossed law for `g` with weight `χ^m` on every scheme test of
 `D(X)` (reflection along the faithfully flat product cover `p ⊗ₘ p`).
* `exists_principal`: with `hΔ`, crossed homomorphism theorem gives `v : k` with `g = gaPt (v • (of (χ ^ m) - 1))`,
 i.e. `P(σ(e)) = v (χ(p e)^m - 1)`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.PolynomialDescent

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaPolynomialDescent {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {X : Type u} [CommGroup X]

/-- The monoid structure underlying the commutative group X. -/
local instance (priority := 10000) monoidOfCommGroupPolynomialDescent : Monoid X :=
  CommMonoid.toMonoid

variable {k : Type u} [CommRing k]

section Map

variable {E : Over (NaiveOrthogonal.Base (A := k))} (σ : E ⟶ AdditiveGroupScheme.object k)
  (P : Polynomial k)

/-- `P ∘ σ` as a `Ga` point on `E`. -/
def polyMap : E ⟶ AdditiveGroupScheme.object k :=
  TwistedDefect.pt E (Polynomial.aeval (TwistedDefect.val σ) P)

/-- The value of `P ∘ σ` at a point is `P` of the value of `σ`. -/
theorem val_polyMap_comp {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) :
    TwistedDefect.val (e ≫ polyMap σ P) = Polynomial.aeval (TwistedDefect.val (e ≫ σ)) P := by
  rw [polyMap, TwistedDefect.val_comp, TwistedDefect.val_pt, ← Polynomial.aeval_algHom_apply,
    ← TwistedDefect.val_comp]

end Map

section Generic

variable [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj N]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (n : N ⟶ E) [IsMonHom n]
  (hk : IsPullback n (toUnit N) p η[affine (A := k) (MonoidAlgebra k X)])
  (j : N ⟶ AdditiveGroupScheme.object k) (σ : E ⟶ AdditiveGroupScheme.object k)
  (hcr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
    TwistedDefect.val ((e₁ * e₂) ≫ σ) =
      TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (e₁ ≫ σ) +
        TwistedDefect.val (e₂ ≫ σ))
  (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
    (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j))
  (P : Polynomial k)
  (hadd : ∀ (S : Type u) [CommRing S] [Algebra k S] (x y : S),
    Polynomial.aeval (x + y) P = Polynomial.aeval x P + Polynomial.aeval y P)
  (hjP : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (a : Y ⟶ N),
    Polynomial.aeval (TwistedDefect.val (a ≫ j)) P = 0)
  (m : ℕ)
  (hcov : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (x : NaiveOrthogonal.globalRing Y),
    Polynomial.aeval (TwistedDefect.val (h ≫ DiagonalDefect.character χ) * x) P =
      TwistedDefect.val (h ≫ DiagonalDefect.character χ) ^ m * Polynomial.aeval x P)

omit [GrpObj N] [IsMonHom n] in
include htr hadd hjP in
/-- **`P ∘ σ` is invariant under the whole kernel.** -/
theorem polyMap_invariant {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) (a : Y ⟶ N) :
    (e * (a ≫ n)) ≫ polyMap σ P = e ≫ polyMap σ P := by
  apply TwistedDefect.val_injective
  rw [val_polyMap_comp, val_polyMap_comp, htr, TwistedDefect.val_mul, hadd, hjP, add_zero]

omit [GrpObj N] [IsMonHom n] in
include hk htr hadd hjP in
/-- **`P ∘ σ` descends along the faithfully flat group map `p`.** -/
theorem exists_descent [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left) :
    ∃ g : affine (A := k) (MonoidAlgebra k X) ⟶ AdditiveGroupScheme.object k,
      p ≫ g = polyMap σ P := by
  have : IsAffine (affine (A := k) (MonoidAlgebra k X)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
  apply AffineRegularFunctionDescent.scheme_exists_factor p (polyMap σ P)
    (AffineFaithfulFlatReflection.cover_coordinates p hf hs)
  intro Y a b h
  have hb : b = a * (KernelDifference.difference p n hk a b h ≫ n) := by
    rw [KernelDifference.difference_n, mul_inv_cancel_left]
  rw [hb, polyMap_invariant n j σ htr P hadd hjP]

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj E] [IsMonHom p] in
/-- The descended map is unique. -/
theorem descent_unique [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left)
    (g g' : affine (A := k) (MonoidAlgebra k X) ⟶ AdditiveGroupScheme.object k)
    (h : p ≫ g = p ≫ g') : g = g' := by
  have : IsAffine (affine (A := k) (MonoidAlgebra k X)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
  apply TwistedDefect.val_injective
  apply AffineFaithfulFlatReflection.coordinate_injective p
    (AffineFaithfulFlatReflection.cover_coordinates p hf hs)
  rw [← TwistedDefect.val_comp, ← TwistedDefect.val_comp, h]

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [IsMonHom p] in
include hcr hadd hcov in
/-- **The right crossed law of `P ∘ σ` with weight `χ^m`** on every scheme test. -/
theorem polyMap_crossed {Y : Over (NaiveOrthogonal.Base (A := k))} (e₁ e₂ : Y ⟶ E) :
    TwistedDefect.val ((e₁ * e₂) ≫ polyMap σ P) =
      TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) ^ m *
          TwistedDefect.val (e₁ ≫ polyMap σ P) +
        TwistedDefect.val (e₂ ≫ polyMap σ P) := by
  have hc := hcov Y (e₂ ≫ p) (TwistedDefect.val (e₁ ≫ σ))
  rw [Category.assoc] at hc
  rw [val_polyMap_comp, val_polyMap_comp, val_polyMap_comp, hcr, hadd, hc]

include hcr hadd hcov in
/-- **The right crossed law of the descended map** on every scheme test of `D(X)`. -/
theorem descent_crossed [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left)
    (g : affine (A := k) (MonoidAlgebra k X) ⟶ AdditiveGroupScheme.object k)
    (hg : p ≫ g = polyMap σ P) {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h₁ h₂ : Y ⟶ affine (A := k) (MonoidAlgebra k X)) :
    TwistedDefect.val ((h₁ * h₂) ≫ g) =
      TwistedDefect.val (h₂ ≫ DiagonalDefect.character χ) ^ m * TwistedDefect.val (h₁ ≫ g) +
        TwistedDefect.val (h₂ ≫ g) := by
  let D := affine (A := k) (MonoidAlgebra k X)
  have : IsAffine D.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
  have : IsAffine (E ⊗ E).left := AffineKernelCharacterDefectDescent.product_affine E E
  have : IsAffine (D ⊗ D).left := AffineKernelCharacterDefectDescent.product_affine D D
  have hZ : TwistedDefect.val ((fst D D * snd D D) ≫ g) =
      TwistedDefect.val (snd D D ≫ DiagonalDefect.character χ) ^ m *
          TwistedDefect.val (fst D D ≫ g) +
        TwistedDefect.val (snd D D ≫ g) := by
    apply AffineFaithfulFlatReflection.coordinate_injective (p ⊗ₘ p)
      (AffineFaithfulFlatReflection.pair_coordinates p hf hs)
    have t1 : NaiveOrthogonal.globalPullback (p ⊗ₘ p)
        (TwistedDefect.val ((fst D D * snd D D) ≫ g)) =
        TwistedDefect.val ((fst E E * snd E E) ≫ polyMap σ P) := by
      rw [← TwistedDefect.val_comp, ← Category.assoc, MonObj.comp_mul, tensorHom_fst,
        tensorHom_snd, ← MonObj.mul_comp, Category.assoc, hg]
    have t2 : NaiveOrthogonal.globalPullback (p ⊗ₘ p)
        (TwistedDefect.val (snd D D ≫ DiagonalDefect.character χ)) =
        TwistedDefect.val (snd E E ≫ p ≫ DiagonalDefect.character χ) := by
      rw [← TwistedDefect.val_comp, ← Category.assoc, tensorHom_snd, Category.assoc]
    have t3 : NaiveOrthogonal.globalPullback (p ⊗ₘ p) (TwistedDefect.val (fst D D ≫ g)) =
        TwistedDefect.val (fst E E ≫ polyMap σ P) := by
      rw [← TwistedDefect.val_comp, ← Category.assoc, tensorHom_fst, Category.assoc, hg]
    have t4 : NaiveOrthogonal.globalPullback (p ⊗ₘ p) (TwistedDefect.val (snd D D ≫ g)) =
        TwistedDefect.val (snd E E ≫ polyMap σ P) := by
      rw [← TwistedDefect.val_comp, ← Category.assoc, tensorHom_snd, Category.assoc, hg]
    rw [map_add, map_mul, map_pow, t1, t2, t3, t4]
    exact polyMap_crossed χ p σ hcr P hadd m hcov (fst E E) (snd E E)
  have h := congrArg (NaiveOrthogonal.globalPullback (lift h₁ h₂)) hZ
  rw [map_add, map_mul, map_pow] at h
  simp only [← TwistedDefect.val_comp, ← Category.assoc, MonObj.comp_mul, D, lift_fst,
    lift_snd] at h
  exact h

omit [GrpObj N] [IsMonHom n] in
include hk hcr htr hadd hjP hcov in
/-- **`P ∘ σ` is principal** (crossed homomorphism theorem): there is `v : k` with `g = gaPt (v • (of (χ ^ m) - 1))`
for the unique descended `g`. -/
theorem exists_principal
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left) :
    ∃ g : affine (A := k) (MonoidAlgebra k X) ⟶ AdditiveGroupScheme.object k,
      p ≫ g = polyMap σ P ∧
        ∃ v : k, g = OverGaExtension.gaPt (v • (MonoidAlgebra.of k X (χ ^ m) - 1)) := by
  obtain ⟨g, hg⟩ := exists_descent p n hk j σ htr P hadd hjP hf hs
  refine ⟨g, hg, ?_⟩
  have hpt {A : Type u} [CommRing A] [Algebra k A] (a : MonoidAlgebra k X →ₐ[k] A) :
      OverGaExtension.gaVal (affineMap a ≫ g) = a (OverGaExtension.gaVal g) := by
    conv_lhs => rw [← OverGaExtension.gaPt_gaVal g]
    rw [OverGaExtension.gaPt_comp, OverGaExtension.gaVal_gaPt]
  have law : ∀ (A : Type u) [CommRing A] [Algebra k A]
      (a a' : WithConv (MonoidAlgebra k X →ₐ[k] A)),
      (a * a').ofConv (OverGaExtension.gaVal g) =
        a.ofConv (OverGaExtension.gaVal g) +
          a.ofConv (MonoidAlgebra.of k X (χ ^ m)) * a'.ofConv (OverGaExtension.gaVal g) := by
    intro A _ _ a a'
    have h := descent_crossed χ p σ hcr P hadd m hcov hf hs g hg (affineMap a'.ofConv)
      (affineMap a.ofConv)
    rw [DiagonalDefect.mul_affineMap hΔ, DiagonalDefect.val_affine, DiagonalDefect.val_affine,
      DiagonalDefect.val_affine, DiagonalDefect.val_affine, ← map_pow, ← map_mul, ← map_add]
      at h
    have h' := OverGaExtension.globalUnit_injective (k := k) h
    rw [hpt, hpt, hpt, DiagonalDefect.gaVal_character, DiagonalDefect.conv_comm] at h'
    rw [h', map_pow, map_pow]
    ring
  obtain ⟨v, hv⟩ := (LocalDensityMass.Foundations.ReductiveGroups.Milne1761.crossedHom_iff (χ ^ m)
    (OverGaExtension.gaVal g)).mp law
  exact ⟨v, by rw [← hv, OverGaExtension.gaPt_gaVal]⟩

end Generic

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.PolynomialDescent
