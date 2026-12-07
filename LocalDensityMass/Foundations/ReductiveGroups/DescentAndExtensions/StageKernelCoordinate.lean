import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SectionPullbackExtension
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.KernelDifferenceCoordinate

/-! # The kernel coordinate of an affine stage (background for Milne 17.61)

Generic part. `R` with `GrpObj (affine R)`, an affine group `Y` over `Spec k`, a group map
`f : Y ⟶ affine R`, a group map `i : N ⟶ Y` with the whole kernel square
`hk : IsPullback i (toUnit N) f η`, and a group map `j : N ⟶ Ga`.
* `kernel_isPullback_general`: in relative coordinates (`AffineExtensionCoordinates.algebra`,
 `tower` of `f`; the square needs no transported group), the same `i` followed by the Γ-Spec iso has the whole kernel square
 over `AffineGaExtensionDescent.projection R Γ(Y)` (`kernel_isPullback` is the Ga case).
* `exists_kernel_coordinate`: from the Γ faithful flatness of `f`, there is `s : Γ(Y)` with
 `coordinates Γ((e * (x ≫ i)) ≫ iso) s = coordinates Γ(e ≫ iso) s + gaVal (x ≫ j)` for every
 `k`-algebra `T : Type u`, `e : affine T ⟶ Y` and `x : affine T ⟶ N` (points of `Y`, its
 group law. The relative structures occur only in the proof, through kernel difference construction).
* `kernel_coordinate_difference`: under that law, for `e ≫ f = e' ≫ f`,
 `coordinates Γ(e' ≫ iso) s - coordinates Γ(e ≫ iso) s = gaVal (difference f i hk e e' h ≫ j)`
 with kernel difference construction's whole-kernel `difference` (the law `j(e⁻¹e') = s(e') - s(e)`).

Stage part. `exists_stage_coordinate`: the same law for pullback extension's pulled-back extension `object q s`
over `affine R`, its kernel `ns q s n hk`, from `[Flat q.left] [Surjective q.left]`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StageKernel

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaStage {k : Type u} [CommRing k] : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

section Generic

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Y.left] [GrpObj Y]
  (f : Y ⟶ affine (A := k) R) [IsMonHom f]
  {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (i : N ⟶ Y) [IsMonHom i] (hk : IsPullback i (toUnit N) f η[affine (A := k) R])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j]

omit [GrpObj Y] [GrpObj N] [IsMonHom i] [IsMonHom f] in
include hk in
/-- **The whole kernel square in relative coordinates**, for the same `i` and any group `N`. -/
theorem kernel_isPullback_general :
    letI := AffineExtensionCoordinates.algebra R f
    letI := AffineExtensionCoordinates.tower R f
    IsPullback (i ≫ (ComponentAffine.globalIso Y).hom) (toUnit _)
      (AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing Y))
      η[affine (A := k) R] := by
  let := AffineExtensionCoordinates.algebra R f
  let := AffineExtensionCoordinates.tower R f
  exact hk.of_iso (Iso.refl _) (ComponentAffine.globalIso Y) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp [AffineExtensionCoordinates.projection_triangle]) (by simp)

include hk in
/-- **A kernel coordinate on the points of `Y`**: `s(e·x) = s(e) + j(x)`. -/
theorem exists_kernel_coordinate
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat) :
    ∃ s : NaiveOrthogonal.globalRing Y,
      ∀ (T : Type u) [CommRing T] [Algebra k T] (e : affine (A := k) T ⟶ Y)
        (x : affine (A := k) T ⟶ N),
        coordinates (NaiveOrthogonal.globalRing Y) ((e * (x ≫ i)) ≫ (ComponentAffine.globalIso Y).hom) s =
          coordinates (NaiveOrthogonal.globalRing Y) (e ≫ (ComponentAffine.globalIso Y).hom) s +
            OverGaExtension.gaVal (x ≫ j) := by
  let := AffineExtensionCoordinates.algebra R f
  let := AffineExtensionCoordinates.tower R f
  let := AffineExtensionCoordinates.group Y
  have : IsMonHom (affineMap (IsScalarTower.toAlgHom k R (NaiveOrthogonal.globalRing Y)) :
      affine (A := k) (NaiveOrthogonal.globalRing Y) ⟶ affine (A := k) R) :=
    AffineExtensionCoordinates.projection_isMonHom R f
  have := AffineExtensionCoordinates.hom_isMonHom Y
  have := AffineExtensionCoordinates.faithfullyFlat R f hff
  have hk' : IsPullback (i ≫ (ComponentAffine.globalIso Y).hom) (toUnit N)
      (affineMap (IsScalarTower.toAlgHom k R (NaiveOrthogonal.globalRing Y)))
      η[affine (A := k) R] :=
    kernel_isPullback_general R f i hk
  obtain ⟨s, hs⟩ := KernelDifference.exists_coordinate R (NaiveOrthogonal.globalRing Y)
    (i ≫ (ComponentAffine.globalIso Y).hom) hk' j
  refine ⟨s, fun T _ _ e x => ?_⟩
  have h := KernelDifference.coordinate_translate R (NaiveOrthogonal.globalRing Y)
    (i ≫ (ComponentAffine.globalIso Y).hom) hk' j s hs (e ≫ (ComponentAffine.globalIso Y).hom) x
  have he : (e * (x ≫ i)) ≫ (ComponentAffine.globalIso Y).hom =
      (e ≫ (ComponentAffine.globalIso Y).hom) * (x ≫ i ≫ (ComponentAffine.globalIso Y).hom) := by
    rw [MonObj.mul_comp, Category.assoc]
  rw [he]
  exact h

omit [GrpObj N] [IsMonHom i] [IsMonHom j] in
/-- Under the translation law, the coordinate difference is `j` of the whole-kernel difference. -/
theorem kernel_coordinate_difference (s : NaiveOrthogonal.globalRing Y)
    (hs : ∀ (T : Type u) [CommRing T] [Algebra k T] (e : affine (A := k) T ⟶ Y)
      (x : affine (A := k) T ⟶ N),
      coordinates (NaiveOrthogonal.globalRing Y) ((e * (x ≫ i)) ≫ (ComponentAffine.globalIso Y).hom) s =
        coordinates (NaiveOrthogonal.globalRing Y) (e ≫ (ComponentAffine.globalIso Y).hom) s +
          OverGaExtension.gaVal (x ≫ j))
    (T : Type u) [CommRing T] [Algebra k T] (e e' : affine (A := k) T ⟶ Y) (h : e ≫ f = e' ≫ f) :
    coordinates (NaiveOrthogonal.globalRing Y) (e' ≫ (ComponentAffine.globalIso Y).hom) s -
        coordinates (NaiveOrthogonal.globalRing Y) (e ≫ (ComponentAffine.globalIso Y).hom) s =
      OverGaExtension.gaVal (KernelDifference.difference f i hk e e' h ≫ j) := by
  have he : e * (KernelDifference.difference f i hk e e' h ≫ i) = e' := by
    rw [KernelDifference.difference_n, ← mul_assoc, mul_inv_cancel, one_mul]
  have h1 := hs T e (KernelDifference.difference f i hk e e' h)
  rw [he] at h1
  rw [h1]
  ring

end Generic

section Stage

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  [GrpObj (affine (A := k) R)] [IsAffine E.left] [IsAffine H.left]
  (q : E ⟶ H) [IsMonHom q] (s : affine (A := k) R ⟶ H) [IsMonHom s] [Mono s]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j]

/-- The group structure of the pulled-back extension (`ClosedGroupPreimage`). -/
local instance objectGroupStage : GrpObj (SectionPullback.object q s) :=
  ClosedGroupPreimage.groupObject q s

/-- **The kernel coordinate of pullback extension's pulled-back stage.** -/
theorem exists_stage_coordinate [Flat q.left] [Surjective q.left] :
    haveI := SectionPullback.object_isAffine R q s
    ∃ c : NaiveOrthogonal.globalRing (SectionPullback.object q s),
      ∀ (T : Type u) [CommRing T] [Algebra k T]
        (e : affine (A := k) T ⟶ SectionPullback.object q s) (x : affine (A := k) T ⟶ N),
        coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
            ((e * (x ≫ SectionPullback.ns q s n hk)) ≫
              (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c =
          coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
              (e ≫ (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c +
            OverGaExtension.gaVal (x ≫ j) := by
  have := SectionPullback.object_isAffine R q s
  have := SectionPullback.ps_isMonHom q s
  have := SectionPullback.ns_isMonHom q s n hk
  exact exists_kernel_coordinate R (SectionPullback.ps q s) (SectionPullback.ns q s n hk)
    (SectionPullback.ns_isPullback q s n hk) j (SectionPullback.coefficient_faithfullyFlat R q s)

end Stage

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StageKernel
