import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LayerHomSection
import LocalDensityMass.Foundations.Unipotence.AdditiveQuotientScalarBinding

/-! # The finite-layer covariance follows from the conjugation law (background for Milne 17.61)

closed additive layer section needs two explicit layer inputs: the finite-branch covariance `hcov` of the same polynomial
`P = AffineFiniteAdditiveSubgroup.polynomial R j`, and the inverse-right conjugation law `hconj`.
The conjugation law implies the finite-branch covariance.

* `weightUnit`, `unitGL`, `unitGL_value`: a regular function `w : D ⟶ Ga` with an inverse `w'`
 (`val w * val w' = 1`) gives a GL1 map `δ` with `δ(h) = w(h)` on every scheme test.
* `covariance_points`: with `hconj` (`n(b) = e⁻¹ n(a) e → j(b) = w(p e) j(a)`), the action
 `α = e⁻¹ n(a) e` on `affine Γ(E) ⊗ affine R` (whole-kernel lift) satisfies equivariance
 triangle for `iE ≫ p ≫ δ` (`iE` the Γ-Spec inverse of `E`); `covariance_values` gives `P(w(p e) x) = w(p e)^deg P · P(x)` on every
 test of `E`. The scalar is exactly `hconj`'s right-conjugation weight.
* `covariance`: the same law for every `h : Y ⟶ D`, reflected through the faithfully flat cover
 `p ⊗ₘ 𝟙 Ga` and pulled back along `lift h (pt x)`.
* `character_covariance`: for `D = affine k[X]`, `w = DiagonalDefect.character χ`, this is root kernel factorization/'s
 `hcov` with `m = natDegree P`.
* `exists_layer_homSection_of_conj`: closed additive layer section's homomorphic layer section from `hconj` ALONE (no `hcov`,
 no `m`), by `finite_or_isIso`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerCovariance

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaLayerCovariance {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

local instance ownGLLayerCovariance {k : Type u} [Field k] :
    GrpObj (Unitriangular.glObject k 1) :=
  NaiveOrthogonal.groupObject 0

section Weight

variable {k : Type u} [Field k] {D : Over (NaiveOrthogonal.Base (A := k))}
  (w w' : D ⟶ AdditiveGroupScheme.object k)
  (hinv : TwistedDefect.val w * TwistedDefect.val w' = 1)

/-- The unit `w` of `Γ(D)`, with inverse `w'`. -/
def weightUnit : (NaiveOrthogonal.globalRing D)ˣ :=
  ⟨TwistedDefect.val w, TwistedDefect.val w', hinv, by rw [mul_comm]; exact hinv⟩

/-- The GL1 map of the unit `w`. -/
def unitGL : D ⟶ Unitriangular.glObject k 1 :=
  (RepresentationProjectiveCharts.scalarUnitEquiv D).symm (weightUnit w w' hinv)

/-- **The GL1 value of `unitGL` is `w`** on every scheme test. -/
theorem unitGL_value (Y : Over (NaiveOrthogonal.Base (A := k))) (h : Y ⟶ D) :
    (RepresentationProjectiveCharts.scalarUnitEquiv Y (h ≫ unitGL w w' hinv)).val =
      TwistedDefect.val (h ≫ w) := by
  rw [RepresentationProjectiveCharts.scalarUnitEquiv_precompose, unitGL,
    MulEquiv.apply_symm_apply, TwistedDefect.val_comp, Units.coe_map]
  rfl

end Weight

section Covariance

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
  {D E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D] [GrpObj E]
  (p : E ⟶ D) [IsMonHom p] (n : affine (A := k) R ⟶ E) [IsMonHom n]
  (hk : IsPullback n (toUnit _) p η[D])
  (w w' : D ⟶ AdditiveGroupScheme.object k)
  (hinv : TwistedDefect.val w * TwistedDefect.val w' = 1)
  (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E)
    (a b : Y ⟶ affine (A := k) R),
    b ≫ n = e⁻¹ * ((a ≫ n) * e) →
      TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ p ≫ w) * TwistedDefect.val (a ≫ j))

omit [IsMonHom n] in
include hk hinv hconj in
/-- **The covariance on the points of `E`** (`covariance_values` with `B = Γ(E)`). -/
theorem covariance_points [Module.Finite k R] [IsAffine E.left]
    (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (x : NaiveOrthogonal.globalRing Y) :
    Polynomial.aeval (TwistedDefect.val (e ≫ p ≫ w) * x)
        (AffineFiniteAdditiveSubgroup.polynomial R j) =
      TwistedDefect.val (e ≫ p ≫ w) ^ (AffineFiniteAdditiveSubgroup.polynomial R j).natDegree *
        Polynomial.aeval x (AffineFiniteAdditiveSubgroup.polynomial R j) := by
  let B := NaiveOrthogonal.globalRing E
  let iE : affine (A := k) B ⟶ E := (ComponentAffine.globalIso E).inv
  let δB : affine (A := k) B ⟶ Unitriangular.glObject k 1 := iE ≫ p ≫ unitGL w w' hinv
  let F := fst (affine (A := k) B) (affine (A := k) R)
  let S := snd (affine (A := k) B) (affine (A := k) R)
  have hfib : (F ≫ iE) ≫ p = ((S ≫ n) * (F ≫ iE)) ≫ p := by
    rw [MonObj.mul_comp, KernelDifference.kernel_comp p n hk, one_mul]
  let α := KernelDifference.difference p n hk (F ≫ iE) ((S ≫ n) * (F ≫ iE)) hfib
  have hα : α ≫ n = (F ≫ iE)⁻¹ * ((S ≫ n) * (F ≫ iE)) :=
    KernelDifference.difference_n p n hk _ _ hfib
  have he : α ≫ j = (𝟙 _ ⊗ₘ j) ≫ ScalarLinearGa.action δB := by
    apply TwistedDefect.val_injective
    have hl : (𝟙 (affine (A := k) B) ⊗ₘ j) = lift F (S ≫ j) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [F, S]
    rw [hconj _ (F ≫ iE) S α hα, hl]
    change _ = CharacterIntersectionIdeals.value (lift F (S ≫ j) ≫ ScalarLinearGa.action δB)
    rw [ScalarLinearGa.action_value]
    have hw := unitGL_value w w' hinv _ (F ≫ iE ≫ p)
    simp only [δB, Category.assoc] at hw ⊢
    rw [hw]
    rfl
  have hc := AdditiveQuotientScalarBinding.covariance_values B R δB j α he Y
    (e ≫ (ComponentAffine.globalIso E).hom) x
  have h1 : (e ≫ (ComponentAffine.globalIso E).hom) ≫ δB = (e ≫ p) ≫ unitGL w w' hinv := by
    simp [δB, iE]
  rw [h1, unitGL_value, Category.assoc] at hc
  exact hc

omit [IsMonHom n] in
include hk hinv hconj in
/-- **The covariance for every scheme point of `D`** (faithfully flat cover `p ⊗ₘ 𝟙 Ga`). -/
theorem covariance [Module.Finite k R] [IsAffine E.left] [IsAffine D.left]
    (hf : Flat p.left) (hs : Surjective p.left)
    (Y : Over (NaiveOrthogonal.Base (A := k))) (h : Y ⟶ D) (x : NaiveOrthogonal.globalRing Y) :
    Polynomial.aeval (TwistedDefect.val (h ≫ w) * x)
        (AffineFiniteAdditiveSubgroup.polynomial R j) =
      TwistedDefect.val (h ≫ w) ^ (AffineFiniteAdditiveSubgroup.polynomial R j).natDegree *
        Polynomial.aeval x (AffineFiniteAdditiveSubgroup.polynomial R j) := by
  let G := AdditiveGroupScheme.object k
  have : IsAffine G.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (AdditiveGroupScheme.Ring k))))
  have : IsAffine (E ⊗ G).left := AffineKernelCharacterDefectDescent.product_affine E G
  have : IsAffine (D ⊗ G).left := AffineKernelCharacterDefectDescent.product_affine D G
  obtain ⟨hF, hS⟩ := AffineFaithfulFlatReflection.tensor_cover p (𝟙 G) hf hs
    (inferInstanceAs (Flat (𝟙 G.left))) (inferInstanceAs (Surjective (𝟙 G.left)))
  have hff := AffineFaithfulFlatReflection.cover_coordinates (p ⊗ₘ 𝟙 G) hF hS
  have hfst : (p ⊗ₘ 𝟙 G) ≫ fst D G ≫ w = fst E G ≫ p ≫ w := by
    rw [← Category.assoc, tensorHom_fst, Category.assoc]
  have hsnd : (p ⊗ₘ 𝟙 G) ≫ snd D G = snd E G := by
    rw [tensorHom_snd, Category.comp_id]
  have hU : Polynomial.aeval (TwistedDefect.val (fst D G ≫ w) * TwistedDefect.val (snd D G))
        (AffineFiniteAdditiveSubgroup.polynomial R j) -
      TwistedDefect.val (fst D G ≫ w) ^ (AffineFiniteAdditiveSubgroup.polynomial R j).natDegree *
        Polynomial.aeval (TwistedDefect.val (snd D G))
          (AffineFiniteAdditiveSubgroup.polynomial R j) = 0 := by
    apply AffineFaithfulFlatReflection.coordinate_injective (p ⊗ₘ 𝟙 G) hff
    simp only [map_zero, map_sub, map_mul, map_pow, ← Polynomial.aeval_algHom_apply,
      ← TwistedDefect.val_comp, hfst, hsnd]
    exact sub_eq_zero.mpr (covariance_points R j p n hk w w' hinv hconj _ (fst E G)
      (TwistedDefect.val (snd E G)))
  have hL := congrArg (NaiveOrthogonal.globalPullback (lift h (TwistedDefect.pt Y x))) hU
  simp only [map_zero, map_sub, map_mul, map_pow, ← Polynomial.aeval_algHom_apply,
    ← TwistedDefect.val_comp] at hL
  have e1 : lift h (TwistedDefect.pt Y x) ≫ fst D G ≫ w = h ≫ w := by
    rw [← Category.assoc, lift_fst]
  have e2 : lift h (TwistedDefect.pt Y x) ≫ snd D G = TwistedDefect.pt Y x := lift_snd _ _
  rw [e1, e2, TwistedDefect.val_pt] at hL
  exact sub_eq_zero.mp hL

end Covariance

variable {X : Type u} [CommGroup X]

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupLayerCovariance : Monoid X :=
  CommMonoid.toMonoid

section Character

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (n : affine (A := k) R ⟶ E) [IsMonHom n]
  (hk : IsPullback n (toUnit _) p η[affine (A := k) (MonoidAlgebra k X)])
  (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E)
    (a b : Y ⟶ affine (A := k) R),
    b ≫ n = e⁻¹ * ((a ≫ n) * e) →
      TwistedDefect.val (b ≫ j) =
        TwistedDefect.val (e ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (a ≫ j))

omit [IsMonHom n] in
include hk hconj in
/-- **root kernel factorization/`hcov` for the character `χ`, with `m = natDegree P`.** -/
theorem character_covariance [Module.Finite k R] [IsAffine E.left]
    (hf : Flat p.left) (hs : Surjective p.left)
    (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (x : NaiveOrthogonal.globalRing Y) :
    Polynomial.aeval (TwistedDefect.val (h ≫ DiagonalDefect.character χ) * x)
        (AffineFiniteAdditiveSubgroup.polynomial R j) =
      TwistedDefect.val (h ≫ DiagonalDefect.character χ) ^
          (AffineFiniteAdditiveSubgroup.polynomial R j).natDegree *
        Polynomial.aeval x (AffineFiniteAdditiveSubgroup.polynomial R j) := by
  have : IsAffine (affine (A := k) (MonoidAlgebra k X)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
  have hinv : TwistedDefect.val (DiagonalDefect.character (k := k) χ) *
      TwistedDefect.val (DiagonalDefect.character (k := k) χ⁻¹) = 1 := by
    simpa only [Category.id_comp] using
      StageDiagonal.character_mul_inv (𝟙 (affine (A := k) (MonoidAlgebra k X))) χ
  exact covariance R j p n hk (DiagonalDefect.character χ) (DiagonalDefect.character χ⁻¹) hinv
    hconj hf hs Y h x

variable [IsAlgClosed k] (σ : E ⟶ AdditiveGroupScheme.object k)
  (hcr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
    TwistedDefect.val ((e₁ * e₂) ≫ σ) =
      TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (e₁ ≫ σ) +
        TwistedDefect.val (e₂ ≫ σ))
  (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ affine (A := k) R),
    (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j))
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))

include hk hcr htr hΔ hconj in
/-- **The UNIQUE homomorphic layer section from the conjugation law ALONE** (no `hcov`, no `m`). -/
theorem exists_layer_homSection_of_conj [IsAffine E.left] (hf : Flat p.left)
    (hs : Surjective p.left) :
    ∃ u : k, ∃ r : E ⟶ affine (A := k) R,
      r ≫ j = RootCorrection.rootCorrection χ p σ u ∧
      (∀ r' : E ⟶ affine (A := k) R, r' ≫ j = RootCorrection.rootCorrection χ p σ u → r' = r) ∧
      ∃ s : affine (A := k) (MonoidAlgebra k X) ⟶ E,
        p ≫ s = KernelSection.tau n r ∧ s ≫ p = 𝟙 _ ∧ IsMonHom s ∧
          ∀ s' : affine (A := k) (MonoidAlgebra k X) ⟶ E, p ≫ s' = KernelSection.tau n r →
            s' = s := by
  rcases AffineFiniteAdditiveSubgroup.finite_or_isIso R j with hfin | hiso
  · have := hfin
    exact LayerHomSection.exists_layer_homSection R j χ p n hk σ hcr htr
      (AffineFiniteAdditiveSubgroup.polynomial R j).natDegree
      (fun Y h x => character_covariance R j χ p n hk hconj hf hs Y h x) hΔ hf hs hconj
  · have := hiso
    have : Mono j := Over.mono_of_mono_left _
    have : IsAffine (affine (A := k) (MonoidAlgebra k X)).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
    obtain ⟨r, hr, huniq, htr', -, -⟩ := RootKernelFactor.isIso_factor χ p n j σ hcr htr hΔ
    obtain ⟨s, hs1, hs2, hsm, hsu⟩ := KernelSection.exists_homSection p n hk r j
      (DiagonalDefect.character χ) σ hf hs htr' hr hcr hconj
    refine ⟨0, r, ?_, ?_, s, hs1, hs2, hsm, hsu⟩
    · rw [LayerHomSection.rootCorrection_zero, hr]
    · intro r' h'
      rw [LayerHomSection.rootCorrection_zero] at h'
      exact huniq r' h'

end Character

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerCovariance
