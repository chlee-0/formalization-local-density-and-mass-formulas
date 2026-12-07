import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TwistedDefectDescent
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.AffineFaithfulFlatReflection

/-! # The layer conjugation law from a faithfully flat cover (background for Milne 17.61)

The conjugation `cQ` is the lift through the same whole kernel square `hk`.

Data. Groups `Q`, `D` with a homomorphism `p : Q ⟶ D`, and a morphism `n : N ⟶ Q` (no group on `N`
and no homomorphism law for `n` are used) whose whole kernel square is `IsPullback n (toUnit N) p η[D]`;
`j : N ⟶ Ga`, `w : D ⟶ Ga`. A cover: an affine group `G` and an affine `J`, a Flat/Surjective
homomorphism `π : G ⟶ Q`, a Flat/Surjective `κ : J ⟶ N`, a morphism `incl : J ⟶ G` with `κ ≫ n = incl ≫ π`, and a conjugation map `cG : G ⊗ J ⟶ J` with
`cG ≫ incl = fst⁻¹ * ((snd ≫ incl) * fst)` (normality of `incl` as data). `Q` and `N` are affine.

* `conj`: the conjugation `cQ : Q ⊗ N ⟶ N`, the kernel lift of `fst⁻¹ * ((snd ≫ n) * fst)`
 (`conj_n`), and `cover_conj : (π ⊗ₘ κ) ≫ cQ = cG ≫ κ` (through `Mono n` from the square).
* `conj_value`: if the cover satisfies the value law at the universal test `G ⊗ J`
 `val (cG ≫ κ ≫ j) = val (fst ≫ π ≫ p ≫ w) * val (snd ≫ κ ≫ j)`, then the same law holds for
 `cQ` on `Q ⊗ N` (faithfully flat reflection along `π ⊗ₘ κ`).
* `hconj_of_cover`: layer covariance's exact inverse-right conjugation law on every scheme test `Y`:
 `b ≫ n = e⁻¹ * ((a ≫ n) * e) → val (b ≫ j) = val (e ≫ p ≫ w) * val (a ≫ j)`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerConjugation

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaLayerConjugation {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {k : Type u} [CommRing k]
  {Q D N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj Q] [GrpObj D]
  (p : Q ⟶ D) [IsMonHom p] (n : N ⟶ Q)
  (hk : IsPullback n (toUnit N) p η[D])

omit [GrpObj Q] [IsMonHom p] in
include hk in
/-- The kernel inclusion is mono (a pullback of a morphism out of the terminal object). -/
theorem kernel_mono : Mono n := by
  have : Mono η[D] := ⟨fun _ _ _ => toUnit_unique _ _⟩
  exact hk.mono_fst_of_mono

include hk in
theorem conj_condition :
    ((fst Q N)⁻¹ * ((snd Q N ≫ n) * fst Q N)) ≫ p = toUnit (Q ⊗ N) ≫ η[D] := by
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hk.w, ← Category.assoc,
    comp_toUnit, ← Hom.one_def, one_mul, inv_mul_cancel, Hom.one_def]

/-- **The conjugation of the layer** `cQ(e, a) = e⁻¹ * a * e` as a morphism `Q ⊗ N ⟶ N`. -/
def conj : Q ⊗ N ⟶ N :=
  hk.lift ((fst Q N)⁻¹ * ((snd Q N ≫ n) * fst Q N)) (toUnit _) (conj_condition p n hk)

theorem conj_n : conj p n hk ≫ n = (fst Q N)⁻¹ * ((snd Q N ≫ n) * fst Q N) :=
  hk.lift_fst _ _ _

/-- Every right conjugate of a layer point is the conjugation map at that point. -/
theorem eq_lift_conj {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ Q) (a b : Y ⟶ N)
    (hb : b ≫ n = e⁻¹ * ((a ≫ n) * e)) : b = lift e a ≫ conj p n hk := by
  have := kernel_mono p n hk
  apply (cancel_mono n).mp
  rw [hb, Category.assoc, conj_n, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc, lift_fst, lift_snd]

variable {G J : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
  (π : G ⟶ Q) [IsMonHom π] (κ : J ⟶ N) (incl : J ⟶ G)
  (hcomp : κ ≫ n = incl ≫ π) (cG : G ⊗ J ⟶ J)
  (hcG : cG ≫ incl = (fst G J)⁻¹ * ((snd G J ≫ incl) * fst G J))

include hcomp hcG in
/-- **The cover computes the conjugation**: `(π ⊗ κ) ≫ cQ = cG ≫ κ`. -/
theorem cover_conj : (π ⊗ₘ κ) ≫ conj p n hk = cG ≫ κ := by
  have := kernel_mono p n hk
  apply (cancel_mono n).mp
  rw [Category.assoc, conj_n, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, tensorHom_fst,
    tensorHom_snd_assoc, Category.assoc, hcomp, ← Category.assoc cG, hcG, MonObj.mul_comp,
    MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]

variable (j : N ⟶ AdditiveGroupScheme.object k) (w : D ⟶ AdditiveGroupScheme.object k)

include hcomp hcG in
/-- **Faithfully flat reflection of the value law** from the universal test `G ⊗ J` to `Q ⊗ N`. -/
theorem conj_value [IsAffine Q.left] [IsAffine N.left] [IsAffine G.left] [IsAffine J.left]
    (hπf : Flat π.left) (hπs : Surjective π.left) (hκf : Flat κ.left) (hκs : Surjective κ.left)
    (hG : TwistedDefect.val (cG ≫ κ ≫ j) =
      TwistedDefect.val (fst G J ≫ π ≫ p ≫ w) * TwistedDefect.val (snd G J ≫ κ ≫ j)) :
    TwistedDefect.val (conj p n hk ≫ j) =
      TwistedDefect.val (fst Q N ≫ p ≫ w) * TwistedDefect.val (snd Q N ≫ j) := by
  have : IsAffine (G ⊗ J).left := AffineKernelCharacterDefectDescent.product_affine G J
  have : IsAffine (Q ⊗ N).left := AffineKernelCharacterDefectDescent.product_affine Q N
  have : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨hf, hs⟩ := AffineFaithfulFlatReflection.tensor_cover π κ hπf hπs hκf hκs
  have hff := AffineFaithfulFlatReflection.cover_coordinates (π ⊗ₘ κ) hf hs
  have hm : conj p n hk ≫ j = TwistedDefect.pt (Q ⊗ N)
      (TwistedDefect.val (fst Q N ≫ p ≫ w) * TwistedDefect.val (snd Q N ≫ j)) := by
    apply AffineFaithfulFlatReflection.hom_ext (π ⊗ₘ κ) hff
    apply TwistedDefect.val_injective
    rw [← Category.assoc, cover_conj p n hk π κ incl hcomp cG hcG, Category.assoc,
      TwistedDefect.val_comp (π ⊗ₘ κ) (TwistedDefect.pt _ _), TwistedDefect.val_pt, map_mul,
      ← TwistedDefect.val_comp, ← TwistedDefect.val_comp, ← Category.assoc (π ⊗ₘ κ) (fst Q N),
      ← Category.assoc (π ⊗ₘ κ) (snd Q N), tensorHom_fst, tensorHom_snd, Category.assoc,
      Category.assoc]
    exact hG
  rw [hm, TwistedDefect.val_pt]

include hk hcomp hcG in
/-- **layer covariance's inverse-right conjugation law on every scheme test**, from the cover's value law. -/
theorem hconj_of_cover [IsAffine Q.left] [IsAffine N.left] [IsAffine G.left] [IsAffine J.left]
    (hπf : Flat π.left) (hπs : Surjective π.left) (hκf : Flat κ.left) (hκs : Surjective κ.left)
    (hG : TwistedDefect.val (cG ≫ κ ≫ j) =
      TwistedDefect.val (fst G J ≫ π ≫ p ≫ w) * TwistedDefect.val (snd G J ≫ κ ≫ j)) :
    ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ Q) (a b : Y ⟶ N),
      b ≫ n = e⁻¹ * ((a ≫ n) * e) →
        TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ p ≫ w) * TwistedDefect.val (a ≫ j) := by
  intro Y e a b hb
  have hv := congrArg (NaiveOrthogonal.globalPullback (lift e a))
    (conj_value p n hk π κ incl hcomp cG hcG j w hπf hπs hκf hκs hG)
  rw [map_mul, ← TwistedDefect.val_comp, ← TwistedDefect.val_comp, ← TwistedDefect.val_comp,
    lift_fst_assoc, lift_snd_assoc, ← Category.assoc, ← eq_lift_conj p n hk e a b hb] at hv
  exact hv

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerConjugation
