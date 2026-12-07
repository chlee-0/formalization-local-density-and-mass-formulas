import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TwistedDefectDescent
import LocalDensityMass.Foundations.FlatDescent.AffineMorphismDescent
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemesBasic

/-! # The kernel-corrected map descends to a homomorphic section (background for Milne 17.61)

Data. Groups `E`, `H`, `N` over `Spec k` (`E` is not assumed commutative), group maps
`p : E ⟶ H` and `n : N ⟶ E` with the whole kernel square `hk : IsPullback n (toUnit N) p η[H]`,
and a morphism `r : E ⟶ N` (supplied, for example, by the root kernel factorization exits).

* `tau`, `comp_tau`: `τ = 𝟙 E * (r ≫ n)⁻¹`, so `τ(e) = e · n(r(e))⁻¹` on every scheme test.
* `tau_translate`, `tau_fibre`, `tau_comp`: from the translation law `htr` (root kernel factorization form
 `r(e · n(a)) = r(e) · a`), `τ` is invariant under kernel translations, constant on the fibres
 of `p` (kernel difference construction whole-kernel difference), and `τ ≫ p = p`.
* `rn_one`, `tau_one`, `tau_mul`: from the multiplicative right crossed law `hcm`
 (`n(r(e₁e₂)) = e₂⁻¹ n(r(e₁)) e₂ · n(r(e₂))`) and commuting points of `N` (`hcomm`),
 `τ(1) = 1` and `τ(e₁e₂) = τ(e₁) τ(e₂)` on every scheme test.
* `exists_section` (`E`, `H` affine, `p` flat and surjective): a UNIQUE `s : H ⟶ E` with
 `p ≫ s = τ`, and `s ≫ p = 𝟙 H` (`exists_unique_factor_of_faithfullyFlat`, `hom_ext`);
 `decompose`: `e = (e ≫ p ≫ s) · n(r(e))`; `section_isMonHom`: under `hcm`/`hcomm`, `s` is a
 group map (`isMonHom_of_points`; the product law is on `H ⊗ H` after the faithfully flat
 pair cover `p ⊗ₘ p`).
* Additive comparison: for a monomorphic group map `j : N ⟶ Ga` and `r ≫ j = x` with the right crossed
 law of weight `w(p e₂)` (`hcx`, root kernel factorization form with a general `w : H ⟶ Ga`) and twisted defect descent's conjugation law
 `hconj`, `comm_points` gives `hcomm` and `crossed_mul` gives `hcm`. `exists_homSection` packages
 the UNIQUE homomorphic section. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelSection

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaKernelSection {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {k : Type u} [CommRing k]
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  (p : E ⟶ H) [IsMonHom p] (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit N) p η[H])
  (r : E ⟶ N)

section Tau

/-- The kernel-corrected map `τ(e) = e · n(r(e))⁻¹`. -/
def tau : E ⟶ E := 𝟙 E * (r ≫ n)⁻¹

omit [GrpObj N] [IsMonHom n] in
theorem comp_tau {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) :
    e ≫ tau n r = e * (e ≫ r ≫ n)⁻¹ := by
  rw [tau, MonObj.comp_mul, Category.comp_id, GrpObj.comp_inv]

/-- **Kernel translations do not change `τ`.** -/
theorem tau_translate
    (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ r = (e ≫ r) * a)
    {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) (a : Y ⟶ N) :
    (e * (a ≫ n)) ≫ tau n r = e ≫ tau n r := by
  have h1 : (e * (a ≫ n)) ≫ r ≫ n = (e ≫ r ≫ n) * (a ≫ n) := by
    rw [← Category.assoc, htr, MonObj.mul_comp, Category.assoc]
  rw [comp_tau, comp_tau, h1]
  group

include hk in
/-- **`τ` is constant on the fibres of `p`** (whole-kernel difference). -/
theorem tau_fibre
    (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ r = (e ≫ r) * a)
    {Y : Over (NaiveOrthogonal.Base (A := k))} (e e' : Y ⟶ E) (h : e ≫ p = e' ≫ p) :
    e ≫ tau n r = e' ≫ tau n r := by
  have he : e' = e * (KernelDifference.difference p n hk e e' h ≫ n) := by
    rw [KernelDifference.difference_n, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [he]
  exact (tau_translate n r htr e _).symm

omit [GrpObj N] [IsMonHom n] in
include hk in
/-- `τ` lies over the identity of `H`: `τ ≫ p = p`. -/
theorem tau_comp : tau n r ≫ p = p := by
  rw [tau, MonObj.mul_comp, Category.id_comp, GrpObj.inv_comp, KernelDifference.kernel_comp p n hk r,
    inv_one, mul_one]

variable (hcm : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
    (e₁ * e₂) ≫ r ≫ n = (e₂⁻¹ * ((e₁ ≫ r ≫ n) * e₂)) * (e₂ ≫ r ≫ n))
  (hcomm : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (a b : Y ⟶ N), a * b = b * a)

omit [GrpObj N] [IsMonHom n] in
include hcm in
/-- The crossed law forces `n(r(1)) = 1`. -/
theorem rn_one (Y : Over (NaiveOrthogonal.Base (A := k))) : (1 : Y ⟶ E) ≫ r ≫ n = 1 := by
  have h := hcm Y 1 1
  rw [mul_one, inv_one, one_mul, mul_one] at h
  exact left_eq_mul.mp h

omit [GrpObj N] [IsMonHom n] in
include hcm in
theorem tau_one (Y : Over (NaiveOrthogonal.Base (A := k))) : (1 : Y ⟶ E) ≫ tau n r = 1 := by
  rw [comp_tau, rn_one n r hcm, inv_one, mul_one]

include hk hcm hcomm in
/-- **`τ` is multiplicative on every scheme test** (no commutativity of `E`). -/
theorem tau_mul {Y : Over (NaiveOrthogonal.Base (A := k))} (e₁ e₂ : Y ⟶ E) :
    (e₁ * e₂) ≫ tau n r = (e₁ ≫ tau n r) * (e₂ ≫ tau n r) := by
  have hfib : e₂⁻¹ ≫ p = (((e₂ ≫ r)⁻¹ ≫ n) * e₂⁻¹) ≫ p := by
    rw [MonObj.mul_comp, KernelDifference.kernel_comp p n hk, one_mul]
  have hd := KernelDifference.difference_n p n hk e₂⁻¹ (((e₂ ≫ r)⁻¹ ≫ n) * e₂⁻¹) hfib
  set d := KernelDifference.difference p n hk e₂⁻¹ (((e₂ ≫ r)⁻¹ ≫ n) * e₂⁻¹) hfib
  have hC : (d ≫ n) * ((e₁ ≫ r)⁻¹ ≫ n) = ((e₁ ≫ r)⁻¹ ≫ n) * (d ≫ n) := by
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, hcomm]
  rw [hd, GrpObj.inv_comp, GrpObj.inv_comp, inv_inv, Category.assoc, Category.assoc] at hC
  rw [comp_tau, comp_tau, comp_tau, hcm]
  calc (e₁ * e₂) * ((e₂⁻¹ * ((e₁ ≫ r ≫ n) * e₂)) * (e₂ ≫ r ≫ n))⁻¹
      = e₁ * ((e₂ * ((e₂ ≫ r ≫ n)⁻¹ * e₂⁻¹)) * (e₁ ≫ r ≫ n)⁻¹) * e₂ := by group
    _ = e₁ * ((e₁ ≫ r ≫ n)⁻¹ * (e₂ * ((e₂ ≫ r ≫ n)⁻¹ * e₂⁻¹))) * e₂ := by rw [hC]
    _ = (e₁ * (e₁ ≫ r ≫ n)⁻¹) * (e₂ * (e₂ ≫ r ≫ n)⁻¹) := by group

end Tau

section Descent

variable [IsAffine E.left] [IsAffine H.left] (hf : Flat p.left) (hs : Surjective p.left)
  (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
    (e * (a ≫ n)) ≫ r = (e ≫ r) * a)

include hk hf hs htr in
/-- **Descent of `τ`**: a UNIQUE `s : H ⟶ E` with `p ≫ s = τ`, and `s` is a section of `p`. -/
theorem exists_section :
    ∃ s : H ⟶ E, p ≫ s = tau n r ∧ s ≫ p = 𝟙 H ∧ ∀ s' : H ⟶ E, p ≫ s' = tau n r → s' = s := by
  have hff := AffineFaithfulFlatReflection.cover_coordinates p hf hs
  obtain ⟨s, hs1, huniq⟩ := AffineMorphismDescent.exists_unique_factor_of_faithfullyFlat p (tau n r) hff
    (fun _ a b h => tau_fibre p n hk r htr a b h)
  refine ⟨s, hs1, ?_, huniq⟩
  apply AffineFaithfulFlatReflection.hom_ext p hff
  rw [← Category.assoc, hs1, tau_comp p n hk r, Category.comp_id]

omit [GrpObj H] [GrpObj N] [IsMonHom p] [IsMonHom n] [IsAffine E.left] [IsAffine H.left] in
/-- Every point splits as `e = s(p e) · n(r(e))`. -/
theorem decompose (s : H ⟶ E) (hs1 : p ≫ s = tau n r) {Y : Over (NaiveOrthogonal.Base (A := k))}
    (e : Y ⟶ E) : e = (e ≫ p ≫ s) * (e ≫ r ≫ n) := by
  rw [hs1, comp_tau, inv_mul_cancel_right]

include hk hf hs in
/-- **The descended section is a group map.** -/
theorem section_isMonHom (s : H ⟶ E) (hs1 : p ≫ s = tau n r)
    (hcm : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
      (e₁ * e₂) ≫ r ≫ n = (e₂⁻¹ * ((e₁ ≫ r ≫ n) * e₂)) * (e₂ ≫ r ≫ n))
    (hcomm : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (a b : Y ⟶ N), a * b = b * a) :
    IsMonHom s := by
  have : IsAffine (E ⊗ E).left := AffineKernelCharacterDefectDescent.product_affine E E
  have : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  have hff2 := AffineFaithfulFlatReflection.pair_coordinates p hf hs
  have hU : (fst H H * snd H H) ≫ s = (fst H H ≫ s) * (snd H H ≫ s) := by
    apply AffineFaithfulFlatReflection.hom_ext (p ⊗ₘ p) hff2
    have hL : (p ⊗ₘ p) ≫ ((fst H H * snd H H) ≫ s) = (fst E E * snd E E) ≫ tau n r := by
      rw [← Category.assoc, MonObj.comp_mul, tensorHom_fst, tensorHom_snd, ← MonObj.mul_comp,
        Category.assoc, hs1]
    have hR : (p ⊗ₘ p) ≫ ((fst H H ≫ s) * (snd H H ≫ s)) =
        (fst E E ≫ tau n r) * (snd E E ≫ tau n r) := by
      rw [MonObj.comp_mul, ← Category.assoc, tensorHom_fst, ← Category.assoc, tensorHom_snd,
        Category.assoc, Category.assoc, hs1]
    rw [hL, hR]
    exact tau_mul p n hk r hcm hcomm (fst E E) (snd E E)
  apply ProductGroup.isMonHom_of_points
  · intro X
    have h1 : (1 : X ⟶ E) ≫ p = (1 : X ⟶ H) := MonObj.one_comp p
    rw [← h1, Category.assoc, hs1, tau_one n r hcm]
  · intro X a b
    have hl : (a * b) ≫ s = lift a b ≫ ((fst H H * snd H H) ≫ s) := by
      rw [← Category.assoc, MonObj.comp_mul, lift_fst, lift_snd]
    have hr : (a ≫ s) * (b ≫ s) = lift a b ≫ ((fst H H ≫ s) * (snd H H ≫ s)) := by
      rw [MonObj.comp_mul, ← Category.assoc, lift_fst, ← Category.assoc, lift_snd]
    rw [hl, hr, hU]

end Descent

section Bridge

variable (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j] [Mono j]
  (w : H ⟶ AdditiveGroupScheme.object k) (x : E ⟶ AdditiveGroupScheme.object k)

omit [GrpObj E] [GrpObj H] [IsMonHom p] [IsMonHom n] in
include j in
/-- Points of `N` commute (`j` is a monomorphic group map into the commutative `Ga`). -/
theorem comm_points {Y : Over (NaiveOrthogonal.Base (A := k))} (a b : Y ⟶ N) : a * b = b * a := by
  apply (cancel_mono j).mp
  apply TwistedDefect.val_injective
  rw [MonObj.mul_comp (g := j), MonObj.mul_comp (g := j), TwistedDefect.val_mul,
    TwistedDefect.val_mul, add_comm]

include hk in
/-- **The multiplicative right crossed law** from the additive one and the conjugation law. -/
theorem crossed_mul (hr : r ≫ j = x)
    (hcx : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
      TwistedDefect.val ((e₁ * e₂) ≫ x) =
        TwistedDefect.val (e₂ ≫ p ≫ w) * TwistedDefect.val (e₁ ≫ x) + TwistedDefect.val (e₂ ≫ x))
    (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a b : Y ⟶ N),
      b ≫ n = e⁻¹ * ((a ≫ n) * e) →
        TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ p ≫ w) * TwistedDefect.val (a ≫ j))
    {Y : Over (NaiveOrthogonal.Base (A := k))} (e₁ e₂ : Y ⟶ E) :
    (e₁ * e₂) ≫ r ≫ n = (e₂⁻¹ * ((e₁ ≫ r ≫ n) * e₂)) * (e₂ ≫ r ≫ n) := by
  have hfib : e₂ ≫ p = (((e₁ ≫ r) ≫ n) * e₂) ≫ p := by
    rw [MonObj.mul_comp, KernelDifference.kernel_comp p n hk, one_mul]
  have hc := KernelDifference.difference_n p n hk e₂ (((e₁ ≫ r) ≫ n) * e₂) hfib
  set c := KernelDifference.difference p n hk e₂ (((e₁ ≫ r) ≫ n) * e₂) hfib
  have hval := hconj Y e₂ (e₁ ≫ r) c hc
  have hrc : (e₁ * e₂) ≫ r = c * (e₂ ≫ r) := by
    apply (cancel_mono j).mp
    apply TwistedDefect.val_injective
    rw [MonObj.mul_comp (g := j), TwistedDefect.val_mul, hval]
    simp only [Category.assoc, hr]
    rw [hcx]
  rw [← Category.assoc, hrc, MonObj.mul_comp (g := n), hc]
  simp only [Category.assoc]

include hk in
/-- The unique homomorphic section of `p` through `τ`. -/
theorem exists_homSection [IsAffine E.left] [IsAffine H.left] (hf : Flat p.left)
    (hs : Surjective p.left)
    (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ r = (e ≫ r) * a)
    (hr : r ≫ j = x)
    (hcx : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
      TwistedDefect.val ((e₁ * e₂) ≫ x) =
        TwistedDefect.val (e₂ ≫ p ≫ w) * TwistedDefect.val (e₁ ≫ x) + TwistedDefect.val (e₂ ≫ x))
    (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a b : Y ⟶ N),
      b ≫ n = e⁻¹ * ((a ≫ n) * e) →
        TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ p ≫ w) * TwistedDefect.val (a ≫ j)) :
    ∃ s : H ⟶ E, p ≫ s = tau n r ∧ s ≫ p = 𝟙 H ∧ IsMonHom s ∧
      ∀ s' : H ⟶ E, p ≫ s' = tau n r → s' = s := by
  obtain ⟨s, hs1, hs2, hu⟩ := exists_section p n hk r hf hs htr
  exact ⟨s, hs1, hs2, section_isMonHom p n hk r hf hs s hs1
    (fun _ e₁ e₂ => crossed_mul p n hk r j w x hr hcx hconj e₁ e₂)
    (fun _ a b => comm_points j a b), hu⟩

end Bridge

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelSection
