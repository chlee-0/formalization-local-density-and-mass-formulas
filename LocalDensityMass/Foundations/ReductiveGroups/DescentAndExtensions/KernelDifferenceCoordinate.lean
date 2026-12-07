import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.AdditiveDifferenceCoordinate
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.OverGaExtensionPoints

/-! # The whole-kernel difference of a stage (background for Milne 17.61)

Frame. Group objects `E, H, N` over `Spec k`, a group map `f : E ⟶ H`, a group map `n : N ⟶ E` with
the whole kernel square `hk : IsPullback n (toUnit N) f η[H]`, and a group map `j : N ⟶ Ga`. No
monomorphism, smoothness, reducedness, characteristic or commutativity premise is used.

* `difference f n hk p q h : Y ⟶ N` is the unique preimage of `p⁻¹ * q` for points `p q : Y ⟶ E`
 with `p ≫ f = q ≫ f` (`difference_n`, `difference_unique`), natural in `Y` (`difference_comp`),
 with `difference_self`, `difference_cocycle` and `difference_translate` (`p⁻¹ * (p * (x ≫ n))`).
* `value = gaVal (difference ≫ j)` on affine tests in `Type u`: `value_cocycle`, `value_self`,
 `value_comp` (every `k`-algebra map) and `value_translate` (`value p (p * (x ≫ n)) = gaVal (x ≫ j)`).
* Affine stage `E = affine S` over `H = affine R` (`R S : Type u`, `R → S` with the same projection `affineMap (IsScalarTower.toAlgHom k R S)` as in `AffineGaExtensionDescent.projection`): `pointDifference a b` for
 `R`-algebra points, natural and additive; `toAdditiveDifference : AdditiveDifference R S` (additive difference construction's
 same structure. Each receiving `R`-algebra gets the composite `k`-structure) and
 `diff_eq_pointDifference` for receiving algebras with their own `k`-structure and scalar tower.
* With `Module.FaithfullyFlat R S`: `exists_coordinate` gives `s : S` with
 `pointDifference a b = b s - a s`; `coordinate_unique` (additive difference construction: `∃ c`, not a unique `c`);
 `coordinate_translate`: for every `k`-algebra `T`, `e : affine T ⟶ affine S` and `x : affine T ⟶ N`,
 `coordinates S (e * (x ≫ n)) s = coordinates S e s + gaVal (x ≫ j)` (law `s(e·n) = s(e) + j(n)`).

The intended instance is `R = k[X]` and `S = Γ(E)` of a stage with its relative coordinates. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open LocalDensityMass.AffineEtaleReduction
open LocalDensityMass.Foundations.ReductiveGroups.Milne1761.OverGaExtension (gaVal gaPt gaVal_gaPt gaPt_gaVal
  gaVal_mul gaPt_comp)

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelDifference

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [CommRing k]

local instance ownGaKernel : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

section Points

variable {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (n : N ⟶ E) (hk : IsPullback n (toUnit N) f η[H])

theorem difference_identity {Y : Over (NaiveOrthogonal.Base (A := k))} (p q : Y ⟶ E)
    (h : p ≫ f = q ≫ f) : (p⁻¹ * q) ≫ f = toUnit Y ≫ η[H] := by
  rw [MonObj.mul_comp, GrpObj.inv_comp, h, inv_mul_cancel, Hom.one_def]

/-- The whole-kernel preimage of `p⁻¹ * q`. -/
def difference {Y : Over (NaiveOrthogonal.Base (A := k))} (p q : Y ⟶ E) (h : p ≫ f = q ≫ f) :
    Y ⟶ N :=
  hk.lift (p⁻¹ * q) (toUnit Y) (difference_identity f p q h)

variable {Y Z : Over (NaiveOrthogonal.Base (A := k))}

theorem difference_n (p q : Y ⟶ E) (h : p ≫ f = q ≫ f) :
    difference f n hk p q h ≫ n = p⁻¹ * q :=
  hk.lift_fst _ _ _

theorem difference_unique (p q : Y ⟶ E) (h : p ≫ f = q ≫ f) (a : Y ⟶ N)
    (ha : a ≫ n = p⁻¹ * q) : a = difference f n hk p q h := by
  apply hk.hom_ext
  · rw [difference_n, ha]
  · exact Subsingleton.elim _ _

theorem difference_comp (a : Z ⟶ Y) (p q : Y ⟶ E) (h : p ≫ f = q ≫ f) :
    a ≫ difference f n hk p q h = difference f n hk (a ≫ p) (a ≫ q)
      (by simpa only [Category.assoc] using congrArg (fun t => a ≫ t) h) := by
  apply difference_unique
  rw [Category.assoc, difference_n, MonObj.comp_mul, GrpObj.comp_inv]

theorem difference_self [GrpObj N] [IsMonHom n] (p : Y ⟶ E) : difference f n hk p p rfl = 1 := by
  symm
  apply difference_unique
  rw [MonObj.one_comp, inv_mul_cancel]

theorem difference_cocycle [GrpObj N] [IsMonHom n] (p q r : Y ⟶ E) (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    difference f n hk p q hpq * difference f n hk q r hqr =
      difference f n hk p r (hpq.trans hqr) := by
  apply difference_unique
  rw [MonObj.mul_comp, difference_n, difference_n]
  group

omit [GrpObj E] [IsMonHom f] in
include hk in
/-- Kernel points lie over the identity. -/
theorem kernel_comp (x : Y ⟶ N) : (x ≫ n) ≫ f = 1 := by
  have h1 : n ≫ f = 1 := by rw [hk.w, Hom.one_def]
  rw [Category.assoc, h1, MonObj.comp_one]

include hk in
theorem translate_fibre (p : Y ⟶ E) (x : Y ⟶ N) : p ≫ f = (p * (x ≫ n)) ≫ f := by
  rw [MonObj.mul_comp, kernel_comp f n hk x, mul_one]

/-- Translation by a kernel point: the difference is that kernel point. -/
theorem difference_translate (p : Y ⟶ E) (x : Y ⟶ N) :
    difference f n hk p (p * (x ≫ n)) (translate_fibre f n hk p x) = x := by
  symm
  apply difference_unique
  rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem difference_congr {p p' q q' : Y ⟶ E} (h : p ≫ f = q ≫ f) (h' : p' ≫ f = q' ≫ f)
    (hp : p = p') (hq : q = q') : difference f n hk p q h = difference f n hk p' q' h' := by
  subst hp hq
  rfl

end Points

/-- The scalar value of a Ga point after any `k`-algebra map. -/
theorem gaVal_comp {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (φ : T →ₐ[k] U) (x : affine (A := k) T ⟶ AdditiveGroupScheme.object k) :
    gaVal (affineMap φ ≫ x) = φ (gaVal x) := by
  conv_lhs => rw [← gaPt_gaVal x]
  rw [gaPt_comp, gaVal_gaPt]

section Values

variable {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (n : N ⟶ E) (hk : IsPullback n (toUnit N) f η[H])
  (j : N ⟶ AdditiveGroupScheme.object k)
variable {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]

/-- The scalar difference `j(p⁻¹ q)` of two `T`-points over the same point of `H`. -/
def value (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) : T :=
  gaVal (difference f n hk p q h ≫ j)

theorem value_cocycle [GrpObj N] [IsMonHom n] [IsMonHom j] (p q r : affine (A := k) T ⟶ E) (hpq : p ≫ f = q ≫ f)
    (hqr : q ≫ f = r ≫ f) :
    value f n hk j p q hpq + value f n hk j q r hqr = value f n hk j p r (hpq.trans hqr) := by
  unfold value
  rw [← gaVal_mul, ← MonObj.mul_comp, difference_cocycle]

theorem value_self [GrpObj N] [IsMonHom n] [IsMonHom j] (p : affine (A := k) T ⟶ E) : value f n hk j p p rfl = 0 := by
  have h := value_cocycle f n hk j p p p rfl rfl
  linear_combination h

theorem value_comp (φ : T →ₐ[k] U) (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) :
    φ (value f n hk j p q h) = value f n hk j (affineMap φ ≫ p) (affineMap φ ≫ q)
      (by simpa only [Category.assoc] using congrArg (fun t => affineMap φ ≫ t) h) := by
  unfold value
  rw [← difference_comp, Category.assoc, gaVal_comp]

theorem value_translate (p : affine (A := k) T ⟶ E) (x : affine (A := k) T ⟶ N) :
    value f n hk j p (p * (x ≫ n)) (translate_fibre f n hk p x) = gaVal (x ≫ j) := by
  unfold value
  rw [difference_translate]

theorem value_congr {p p' q q' : affine (A := k) T ⟶ E} (h : p ≫ f = q ≫ f)
    (h' : p' ≫ f = q' ≫ f) (hp : p = p') (hq : q = q') :
    value f n hk j p q h = value f n hk j p' q' h' := by
  subst hp hq
  rfl

end Values

section Stage

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  [IsMonHom (affineMap (IsScalarTower.toAlgHom k R S) :
    affine (A := k) S ⟶ affine (A := k) R)]
  {N : Over (NaiveOrthogonal.Base (A := k))}
  (n : N ⟶ affine (A := k) S)
  (hk : IsPullback n (toUnit N) (affineMap (IsScalarTower.toAlgHom k R S)) η[affine (A := k) R])
  (j : N ⟶ AdditiveGroupScheme.object k)

section TowerPoints

variable {T U : Type u} [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
  [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]

/-- An `R`-algebra point of `S` as a `T`-point of `affine S` (the body of `point`). -/
def point (a : S →ₐ[R] T) : affine (A := k) T ⟶ affine (A := k) S :=
  affineMap (a.restrictScalars k)

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
    [IsMonHom (affineMap (IsScalarTower.toAlgHom k R S) : affine (A := k) S ⟶ affine (A := k) R)] in
theorem same_fibre (a b : S →ₐ[R] T) :
    point R S a ≫ affineMap (IsScalarTower.toAlgHom k R S) =
      point R S b ≫ affineMap (IsScalarTower.toAlgHom k R S) := by
  unfold point
  rw [← affineMap_comp, ← affineMap_comp]
  congr 1
  apply AlgHom.ext
  intro r
  exact (a.commutes r).trans (b.commutes r).symm

/-- The kernel difference of two `R`-algebra points. -/
def pointDifference (a b : S →ₐ[R] T) : T :=
  value (affineMap (IsScalarTower.toAlgHom k R S)) n hk j (point R S a) (point R S b)
    (same_fibre R S a b)

theorem pointDifference_cocycle [GrpObj N] [IsMonHom n] [IsMonHom j] (a b c : S →ₐ[R] T) :
    pointDifference R S n hk j a c = pointDifference R S n hk j a b +
      pointDifference R S n hk j b c :=
  (value_cocycle _ _ _ _ _ _ _ _ _).symm

theorem pointDifference_natural (φ : T →ₐ[R] U) (a b : S →ₐ[R] T) :
    φ (pointDifference R S n hk j a b) =
      pointDifference R S n hk j (φ.comp a) (φ.comp b) := by
  have h := value_comp (affineMap (IsScalarTower.toAlgHom k R S)) n hk j
    (φ.restrictScalars k) (point R S a) (point R S b) (same_fibre R S a b)
  have hcomp (a : S →ₐ[R] T) : (φ.comp a).restrictScalars k =
      (φ.restrictScalars k).comp (a.restrictScalars k) := rfl
  rw [AlgHom.restrictScalars_apply] at h
  rw [pointDifference, h, pointDifference]
  apply value_congr
  · simp only [point, hcomp, affineMap_comp]
  · simp only [point, hcomp, affineMap_comp]

end TowerPoints

/-- Additive difference construction's same `AdditiveDifference` of the stage: every receiving `R`-algebra `A : Type u` is a
`k`-algebra through `k → R → A`. -/
def toAdditiveDifference [GrpObj N] [IsMonHom n] [IsMonHom j] : AdditiveDifference R S where
  diff A _ _ g g' :=
    letI : Algebra k A := Algebra.compHom A (algebraMap k R)
    haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
    pointDifference R S n hk j g g'
  diff_comp A B _ _ _ _ φ g g' := by
    let : Algebra k A := Algebra.compHom A (algebraMap k R)
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra k B := Algebra.compHom B (algebraMap k R)
    have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
    exact pointDifference_natural R S n hk j φ g g'
  diff_add A _ _ g g' g'' := by
    let : Algebra k A := Algebra.compHom A (algebraMap k R)
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
    exact pointDifference_cocycle R S n hk j g g' g''

/-- For a receiving algebra with its own `k`-structure and scalar tower, additive difference construction's difference is the
kernel difference. -/
theorem diff_eq_pointDifference [GrpObj N] [IsMonHom n] [IsMonHom j] (T : Type u) [CommRing T] [Algebra R T] [instT : Algebra k T]
    [IsScalarTower k R T] (a b : S →ₐ[R] T) :
    (toAdditiveDifference R S n hk j).diff T a b = pointDifference R S n hk j a b := by
  have h : Algebra.compHom T (algebraMap k R) = instT :=
    Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply k R T r).symm
  subst h
  rfl

section Coordinate

variable [GrpObj N] [IsMonHom n] [IsMonHom j] [Module.FaithfullyFlat R S]

/-- **The stage coordinate**: `j(e⁻¹ e') = e'(s) - e(s)` for all `R`-algebra points. -/
theorem exists_coordinate :
    ∃ s : S, ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
      (a b : S →ₐ[R] T), pointDifference R S n hk j a b = b s - a s := by
  obtain ⟨s, hs⟩ := (toAdditiveDifference R S n hk j).exists_coordinate
  exact ⟨s, fun T _ _ _ _ a b => by rw [← diff_eq_pointDifference]; exact hs T a b⟩

/-- Uniqueness modulo the base ( `coordinate_unique`): `∃ c`, not a unique `c`. -/
theorem coordinate_unique (s t : S)
    (hs : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
      (a b : S →ₐ[R] T), pointDifference R S n hk j a b = b s - a s)
    (ht : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
      (a b : S →ₐ[R] T), pointDifference R S n hk j a b = b t - a t) :
    ∃ c : R, t = s + algebraMap R S c := by
  refine (toAdditiveDifference R S n hk j).coordinate_unique s t (fun A _ _ g g' => ?_)
    (fun A _ _ g g' => ?_)
  · let : Algebra k A := Algebra.compHom A (algebraMap k R)
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
    exact hs A g g'
  · let : Algebra k A := Algebra.compHom A (algebraMap k R)
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
    exact ht A g g'

end Coordinate

section KPoints

variable {T : Type u} [CommRing T] [Algebra k T]

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
    [IsMonHom (affineMap (IsScalarTower.toAlgHom k R S) : affine (A := k) S ⟶ affine (A := k) R)] in
/-- The coordinates of a `T`-point of `affine S` restricted to `R` are those of its image. -/
theorem coordinates_projection (e : affine (A := k) T ⟶ affine (A := k) S) :
    coordinates R (e ≫ affineMap (IsScalarTower.toAlgHom k R S)) =
      (coordinates S e).comp (IsScalarTower.toAlgHom k R S) := by
  conv_lhs => rw [← affineMap_coordinates S e, ← affineMap_comp, coordinates_affineMap]

/-- **Translation law of a coordinate on every `k`-algebra point**: `s(e·x) = s(e) + j(x)`. -/
theorem coordinate_translate (s : S)
    (hs : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
      (a b : S →ₐ[R] T), pointDifference R S n hk j a b = b s - a s)
    (e : affine (A := k) T ⟶ affine (A := k) S) (x : affine (A := k) T ⟶ N) :
    coordinates S (e * (x ≫ n)) s = coordinates S e s + gaVal (x ≫ j) := by
  let c : R →ₐ[k] T := coordinates R (e ≫ affineMap (IsScalarTower.toAlgHom k R S))
  let : Algebra R T := c.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algHom c
  have hfib := translate_fibre (affineMap (IsScalarTower.toAlgHom k R S)) n hk e x
  have hc : c = (coordinates S e).comp (IsScalarTower.toAlgHom k R S) :=
    coordinates_projection R S e
  have hc' : c = (coordinates S (e * (x ≫ n))).comp (IsScalarTower.toAlgHom k R S) := by
    rw [← coordinates_projection R S (e * (x ≫ n)), ← hfib]
  let a : S →ₐ[R] T :=
    { coordinates S e with
      commutes' := fun r => by
        change coordinates S e (algebraMap R S r) = c r
        rw [hc]
        rfl }
  let b : S →ₐ[R] T :=
    { coordinates S (e * (x ≫ n)) with
      commutes' := fun r => by
        change coordinates S (e * (x ≫ n)) (algebraMap R S r) = c r
        rw [hc']
        rfl }
  have ha : point R S a = e := by
    rw [point]
    conv_rhs => rw [← affineMap_coordinates S e]
    rfl
  have hb : point R S b = e * (x ≫ n) := by
    rw [point]
    conv_rhs => rw [← affineMap_coordinates S (e * (x ≫ n))]
    rfl
  have h := hs T a b
  rw [pointDifference, value_congr (affineMap (IsScalarTower.toAlgHom k R S)) n hk j _
    (translate_fibre (affineMap (IsScalarTower.toAlgHom k R S)) n hk e x) ha hb,
    value_translate] at h
  change gaVal (x ≫ j) = coordinates S (e * (x ≫ n)) s - coordinates S e s at h
  linear_combination -h

end KPoints

end Stage

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelDifference
