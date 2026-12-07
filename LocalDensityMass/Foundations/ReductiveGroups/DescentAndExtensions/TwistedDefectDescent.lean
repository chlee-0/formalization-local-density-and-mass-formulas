import LocalDensityMass.Geometry.Components.ReflectionAndDickson.AffineFaithfulFlatReflection
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.KernelDifferenceCoordinate

/-! # Descent of the twisted multiplication defect (background for Milne 17.61)

Data. Groups `E`, `H`, `N` over `Spec k` (`E` is not assumed commutative), group maps
`p : E ⟶ H`, `n : N ⟶ E` with the whole kernel square `hk : IsPullback n (toUnit N) p η[H]`,
a group map `j : N ⟶ Ga`, a morphism `s : E ⟶ Ga` and a regular function `w : H ⟶ Ga`.
Values of `Ga` points on a scheme `X` are elements of the ring `Γ(X)`
(`AdditiveGroupScheme.schemePointsMulEquiv`); `val` and `pt` are the two directions.

* `point`, `map`: the twisted right defect `β(e₁, e₂) = s(e₁ e₂) - w(p e₂) s(e₁) - s(e₂)` on
 every scheme test, and on `E ⊗ E`; `val_point`, `point_comp`, `map_points`.
* `point_translate`: from the translation law `hs : s(e · n(a)) = s(e) + j(a)` and the
 conjugation law `hconj : j(b) = w(p e) j(a)` whenever `n(b) = e⁻¹ n(a) e`, the defect is
 invariant under both kernel translations (no commutativity of `E`).
* `exists_defect`: for `p` flat and surjective (`E`, `H` affine) there is `c : H ⊗ H ⟶ Ga` with
 `(p ⊗ₘ p) ≫ c = map`; `pullback_value`: `c(p e₁, p e₂) = β(e₁, e₂)`.
* `point_cocycle`, `cocycle`: for multiplicative `w` (`hw`), the right 2-cocycle law
 `w(h₃) c(h₁, h₂) - c(h₁, h₂ h₃) + c(h₁ h₂, h₃) - c(h₂, h₃) = 0` on every scheme test of `H`,
 proved in `Γ(H ⊗ (H ⊗ H))` by injectivity of the faithfully flat cube cover. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TwistedDefect

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [CommRing k]

local instance ownGaTwisted : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

section Values

/-- The ring value in `Γ(X)` of a `Ga` point on `X`. -/
def val {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ AdditiveGroupScheme.object k) :
    NaiveOrthogonal.globalRing X :=
  (AdditiveGroupScheme.schemePointsMulEquiv k X q).toAdd

/-- The `Ga` point on `X` with a given ring value. -/
def pt (X : Over (NaiveOrthogonal.Base (A := k))) (t : NaiveOrthogonal.globalRing X) :
    X ⟶ AdditiveGroupScheme.object k :=
  (AdditiveGroupScheme.schemePointsMulEquiv k X).symm (Multiplicative.ofAdd t)

variable {X Y : Over (NaiveOrthogonal.Base (A := k))}

theorem val_pt (t : NaiveOrthogonal.globalRing X) : val (pt X t) = t := by
  simp only [val, pt, MulEquiv.apply_symm_apply, toAdd_ofAdd]

theorem val_injective : Function.Injective (val (k := k) (X := X)) := fun _ _ h =>
  (AdditiveGroupScheme.schemePointsMulEquiv k X).injective (Multiplicative.toAdd.injective h)

theorem val_comp (a : Y ⟶ X) (q : X ⟶ AdditiveGroupScheme.object k) :
    val (a ≫ q) = NaiveOrthogonal.globalPullback a (val q) := by
  rw [val, AdditiveGroupScheme.schemePoints_comp]
  rfl

theorem val_mul (q q' : X ⟶ AdditiveGroupScheme.object k) : val (q * q') = val q + val q' :=
  AdditiveGroupScheme.schemePoints_mul k X q q'

end Values

section Defect

variable {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  (p : E ⟶ H) [IsMonHom p] (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit N) p η[H])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j]
  (s : E ⟶ AdditiveGroupScheme.object k) (w : H ⟶ AdditiveGroupScheme.object k)

variable {X Y : Over (NaiveOrthogonal.Base (A := k))}

/-- The twisted RIGHT defect `s(e₁ e₂) - w(p e₂) s(e₁) - s(e₂)` as a `Ga` point. -/
def point (e₁ e₂ : X ⟶ E) : X ⟶ AdditiveGroupScheme.object k :=
  pt X (val ((e₁ * e₂) ≫ s) - val (e₂ ≫ p ≫ w) * val (e₁ ≫ s) - val (e₂ ≫ s))

omit [GrpObj H] [IsMonHom p] in
theorem val_point (e₁ e₂ : X ⟶ E) :
    val (point p s w e₁ e₂) =
      val ((e₁ * e₂) ≫ s) - val (e₂ ≫ p ≫ w) * val (e₁ ≫ s) - val (e₂ ≫ s) :=
  val_pt _

omit [GrpObj H] [IsMonHom p] in
theorem point_comp (a : Y ⟶ X) (e₁ e₂ : X ⟶ E) :
    a ≫ point p s w e₁ e₂ = point p s w (a ≫ e₁) (a ≫ e₂) := by
  apply val_injective
  rw [val_comp, val_point, val_point, map_sub, map_sub, map_mul, ← val_comp, ← val_comp,
    ← val_comp, ← val_comp]
  simp only [← Category.assoc, MonObj.comp_mul]

/-- The defect on `E ⊗ E`, evaluated at the two projections. -/
def map : E ⊗ E ⟶ AdditiveGroupScheme.object k := point p s w (fst E E) (snd E E)

omit [GrpObj H] [IsMonHom p] in
theorem map_points (e₁ e₂ : X ⟶ E) : lift e₁ e₂ ≫ map p s w = point p s w e₁ e₂ := by
  rw [map, point_comp, lift_fst, lift_snd]

variable (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (e : X ⟶ E) (a : X ⟶ N),
    (e * (a ≫ n)) ≫ s = (e ≫ s) * (a ≫ j))
  (hconj : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (e : X ⟶ E) (a b : X ⟶ N),
    b ≫ n = e⁻¹ * ((a ≫ n) * e) → val (b ≫ j) = val (e ≫ p ≫ w) * val (a ≫ j))

include hk hs hconj in
/-- **Invariance under both kernel translations**, without commutativity of `E`. -/
theorem point_translate (e₁ e₂ : X ⟶ E) (a b : X ⟶ N) :
    point p s w (e₁ * (a ≫ n)) (e₂ * (b ≫ n)) = point p s w e₁ e₂ := by
  have hfib : e₂ ≫ p = ((a ≫ n) * e₂) ≫ p := by
    rw [MonObj.mul_comp, KernelDifference.kernel_comp p n hk a, one_mul]
  have hc := KernelDifference.difference_n p n hk e₂ ((a ≫ n) * e₂) hfib
  set c := KernelDifference.difference p n hk e₂ ((a ≫ n) * e₂) hfib
  have he : (e₁ * (a ≫ n)) * (e₂ * (b ≫ n)) = (e₁ * e₂) * ((c * b) ≫ n) := by
    rw [MonObj.mul_comp, hc]
    group
  have hp2 : (e₂ * (b ≫ n)) ≫ p = e₂ ≫ p := by
    rw [MonObj.mul_comp, KernelDifference.kernel_comp p n hk b, mul_one]
  have hw2 : (e₂ * (b ≫ n)) ≫ p ≫ w = e₂ ≫ p ≫ w := by
    rw [← Category.assoc, hp2, Category.assoc]
  apply val_injective
  rw [val_point, val_point, he, hw2, hs X (e₁ * e₂) (c * b), hs X e₁ a, hs X e₂ b,
    MonObj.mul_comp c b j, val_mul, val_mul, val_mul, val_mul,
    hconj X e₂ a c hc]
  ring

include hk hs hconj in
/-- **The defect descends to `H ⊗ H`** along the faithfully flat product cover. -/
theorem exists_defect [IsAffine E.left] [IsAffine H.left] (hf : Flat p.left)
    (hsurj : Surjective p.left) :
    ∃ c : H ⊗ H ⟶ AdditiveGroupScheme.object k, (p ⊗ₘ p) ≫ c = map p s w := by
  have : IsAffine (E ⊗ E).left := AffineKernelCharacterDefectDescent.product_affine E E
  have : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  apply AffineRegularFunctionDescent.scheme_exists_factor (p ⊗ₘ p) (map p s w)
    (AffineFaithfulFlatReflection.pair_coordinates p hf hsurj)
  intro X u v h
  have h1 : (u ≫ fst E E) ≫ p = (v ≫ fst E E) ≫ p := by
    simpa only [Category.assoc, tensorHom_fst] using congrArg (fun z => z ≫ fst H H) h
  have h2 : (u ≫ snd E E) ≫ p = (v ≫ snd E E) ≫ p := by
    simpa only [Category.assoc, tensorHom_snd] using congrArg (fun z => z ≫ snd H H) h
  have hpoint (r : X ⟶ E ⊗ E) : r ≫ map p s w = point p s w (r ≫ fst E E) (r ≫ snd E E) := by
    rw [map, point_comp]
  have e1 : v ≫ fst E E =
      (u ≫ fst E E) * (KernelDifference.difference p n hk _ _ h1 ≫ n) := by
    rw [KernelDifference.difference_n, mul_inv_cancel_left]
  have e2 : v ≫ snd E E =
      (u ≫ snd E E) * (KernelDifference.difference p n hk _ _ h2 ≫ n) := by
    rw [KernelDifference.difference_n, mul_inv_cancel_left]
  rw [hpoint, hpoint, e1, e2, point_translate p n hk j s w hs hconj]

variable (c : H ⊗ H ⟶ AdditiveGroupScheme.object k) (hc : (p ⊗ₘ p) ≫ c = map p s w)

omit [GrpObj H] [IsMonHom p] in
include hc in
/-- The descended defect evaluated at image points is the defect upstairs. -/
theorem pullback_value (e₁ e₂ : X ⟶ E) : lift (e₁ ≫ p) (e₂ ≫ p) ≫ c = point p s w e₁ e₂ := by
  have he : lift (e₁ ≫ p) (e₂ ≫ p) = lift e₁ e₂ ≫ (p ⊗ₘ p) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst]
    · rw [lift_snd, Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd]
  rw [he, Category.assoc, hc, map_points]

variable (hw : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (h h' : X ⟶ H),
    val ((h * h') ≫ w) = val (h ≫ w) * val (h' ≫ w))

include hw in
/-- The right 2-cocycle law of the defect upstairs (multiplicative `w`). -/
theorem point_cocycle (e₁ e₂ e₃ : X ⟶ E) :
    val (e₃ ≫ p ≫ w) * val (point p s w e₁ e₂) - val (point p s w e₁ (e₂ * e₃)) +
        val (point p s w (e₁ * e₂) e₃) - val (point p s w e₂ e₃) = 0 := by
  have h23 : val ((e₂ * e₃) ≫ p ≫ w) = val (e₂ ≫ p ≫ w) * val (e₃ ≫ p ≫ w) := by
    rw [← Category.assoc, MonObj.mul_comp, hw]
    simp only [Category.assoc]
  rw [val_point, val_point, val_point, val_point, mul_assoc e₁ e₂ e₃, h23]
  ring

omit [GrpObj H] [IsMonHom p] in
theorem val_pullback_lift (a : Y ⟶ X) (q r : X ⟶ H) :
    NaiveOrthogonal.globalPullback a (val (lift q r ≫ c)) = val (lift (a ≫ q) (a ≫ r) ≫ c) := by
  rw [← val_comp, ← Category.assoc, comp_lift]

include hc hw in
/-- **The right 2-cocycle law of the descended defect on every scheme test of `H`.** -/
theorem cocycle [IsAffine E.left] [IsAffine H.left] (hf : Flat p.left)
    (hsurj : Surjective p.left) (h₁ h₂ h₃ : X ⟶ H) :
    val (h₃ ≫ w) * val (lift h₁ h₂ ≫ c) - val (lift h₁ (h₂ * h₃) ≫ c) +
        val (lift (h₁ * h₂) h₃ ≫ c) - val (lift h₂ h₃ ≫ c) = 0 := by
  have : IsAffine (E ⊗ E).left := AffineKernelCharacterDefectDescent.product_affine E E
  have : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  have : IsAffine (E ⊗ (E ⊗ E)).left :=
    AffineKernelCharacterDefectDescent.product_affine E (E ⊗ E)
  have : IsAffine (H ⊗ (H ⊗ H)).left :=
    AffineKernelCharacterDefectDescent.product_affine H (H ⊗ H)
  let g₁ : H ⊗ (H ⊗ H) ⟶ H := fst H (H ⊗ H)
  let g₂ : H ⊗ (H ⊗ H) ⟶ H := snd H (H ⊗ H) ≫ fst H H
  let g₃ : H ⊗ (H ⊗ H) ⟶ H := snd H (H ⊗ H) ≫ snd H H
  let e₁ : E ⊗ (E ⊗ E) ⟶ E := fst E (E ⊗ E)
  let e₂ : E ⊗ (E ⊗ E) ⟶ E := snd E (E ⊗ E) ≫ fst E E
  let e₃ : E ⊗ (E ⊗ E) ⟶ E := snd E (E ⊗ E) ≫ snd E E
  let P : E ⊗ (E ⊗ E) ⟶ H ⊗ (H ⊗ H) := p ⊗ₘ (p ⊗ₘ p)
  have hc1 : P ≫ g₁ = e₁ ≫ p := tensorHom_fst _ _
  have hc2 : P ≫ g₂ = e₂ ≫ p := by
    have h := congrArg (fun z => z ≫ fst H H) (tensorHom_snd p (p ⊗ₘ p))
    simpa only [Category.assoc, tensorHom_fst, g₂, e₂, P] using h
  have hc3 : P ≫ g₃ = e₃ ≫ p := by
    dsimp [g₃, e₃, P]
    rw [← Category.assoc (p ⊗ₘ (p ⊗ₘ p)) (snd H (H ⊗ H)) (snd H H), tensorHom_snd,
      Category.assoc, tensorHom_snd]
    simp only [Category.assoc]
  have hZ : val (g₃ ≫ w) * val (lift g₁ g₂ ≫ c) - val (lift g₁ (g₂ * g₃) ≫ c) +
      val (lift (g₁ * g₂) g₃ ≫ c) - val (lift g₂ g₃ ≫ c) = 0 := by
    apply AffineFaithfulFlatReflection.coordinate_injective P
      (AffineFaithfulFlatReflection.cube_coordinates p hf hsurj)
    have t1 : NaiveOrthogonal.globalPullback P (val (g₃ ≫ w)) = val (e₃ ≫ p ≫ w) := by
      rw [← val_comp, ← Category.assoc, hc3, Category.assoc]
    have t2 : NaiveOrthogonal.globalPullback P (val (lift g₁ g₂ ≫ c)) =
        val (point p s w e₁ e₂) := by
      rw [val_pullback_lift, hc1, hc2, pullback_value p s w c hc]
    have t3 : NaiveOrthogonal.globalPullback P (val (lift g₁ (g₂ * g₃) ≫ c)) =
        val (point p s w e₁ (e₂ * e₃)) := by
      rw [val_pullback_lift, MonObj.comp_mul, hc1, hc2, hc3, ← MonObj.mul_comp,
        pullback_value p s w c hc]
    have t4 : NaiveOrthogonal.globalPullback P (val (lift (g₁ * g₂) g₃ ≫ c)) =
        val (point p s w (e₁ * e₂) e₃) := by
      rw [val_pullback_lift, MonObj.comp_mul, hc1, hc2, hc3, ← MonObj.mul_comp,
        pullback_value p s w c hc]
    have t5 : NaiveOrthogonal.globalPullback P (val (lift g₂ g₃ ≫ c)) =
        val (point p s w e₂ e₃) := by
      rw [val_pullback_lift, hc2, hc3, pullback_value p s w c hc]
    rw [map_zero, map_sub, map_add, map_sub, map_mul, t1, t2, t3, t4, t5]
    exact point_cocycle p s w hw e₁ e₂ e₃
  let L : X ⟶ H ⊗ (H ⊗ H) := lift h₁ (lift h₂ h₃)
  have hL1 : L ≫ g₁ = h₁ := lift_fst _ _
  have hL2 : L ≫ g₂ = h₂ := by simp only [L, g₂, ← Category.assoc, lift_snd, lift_fst]
  have hL3 : L ≫ g₃ = h₃ := by simp only [L, g₃, ← Category.assoc, lift_snd]
  have h := congrArg (NaiveOrthogonal.globalPullback L) hZ
  rw [map_zero, map_sub, map_add, map_sub, map_mul, ← val_comp, ← Category.assoc, hL3,
    val_pullback_lift, val_pullback_lift, val_pullback_lift, val_pullback_lift,
    MonObj.comp_mul, MonObj.comp_mul, hL1, hL2, hL3] at h
  exact h

end Defect

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TwistedDefect
