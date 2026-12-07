import LocalDensityMass.Foundations.Unipotence.ClosedSubgroupSolvableSeries
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineExtensionCoordinates
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-! # An extension pulled back along a homomorphic section (background for Milne 17.61)

Data over a field `k`: group objects `E, H, D, N` over the base, a group map `q : E ⟶ H` with
kernel `n : N ⟶ E` given by the whole square `hk : IsPullback n (toUnit _) q η[H]`, and a group map
`s : D ⟶ H` which is a monomorphism (`section_mono` derives this from a retraction `s ≫ p0 = 𝟙`).
Nothing about Ga, smoothness or characters is assumed.

* `object q s` = `ClosedGroupPreimage.object q s` (the pullback) with its group structure;
 `ps q s : object ⟶ D` (second projection), `ps_isMonHom`, `fst_isMonHom'`.
* `ns q n hk s : N ⟶ object`, the lift of `n` and `toUnit ≫ η[D]`: `ns_fst`, `ns_ps`, `ns_isMonHom`
 (via `GroupSchemeKernel.factor_isMonHom` through the monic first projection) and the whole kernel
 square `ns_isPullback : IsPullback ns (toUnit _) ps η[D]` (pasting with the pullback square).
* `ps_flat`, `ps_surjective`: flatness / surjectivity of `q.left` pass to `ps.left` by base change
 of the underlying Scheme pullback.
* `conj_transport`: for every test `T`, `e : T ⟶ object` and `a b : T ⟶ N`, the ambient law
 `(e ≫ fst) * (a ≫ n) * (e ≫ fst)⁻¹ = b ≫ n` gives `e * (a ≫ ns) * e⁻¹ = b ≫ ns` (same `n`, no
 character convention).
* Affine pullback (`D = affine R`, `E`, `H` affine): `object_isAffine`, faithful flatness of the exact
 global coefficient map (`coefficient_faithfullyFlat`, from flatness and surjectivity of the affine map), relative coordinates `moduleFaithfullyFlat` and `projection_isMonHom'`; for the
 canonical Ga kernel, `ga_kernel_isPullback` is `AffineExtensionCoordinates.kernel_isPullback`
 for the same `ns`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SectionPullback

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- A map with a retraction (e.g. a homomorphic section) is a monomorphism. -/
theorem section_mono {C : Type*} [Category C] {D H : C} (s : D ⟶ H) (p0 : H ⟶ D)
    (hs : s ≫ p0 = 𝟙 D) : Mono s := by
  haveI : IsSplitMono s := IsSplitMono.mk' ⟨p0, hs⟩
  infer_instance

section Group

variable {k : Type u} [Field k]
  {E H D N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj D] [GrpObj N]

variable (q : E ⟶ H) [IsMonHom q] (s : D ⟶ H) [IsMonHom s] [Mono s]

/-- The pullback of `q` along `s` (`ClosedGroupPreimage.object`). -/
abbrev object : Over (NaiveOrthogonal.Base (A := k)) := ClosedGroupPreimage.object q s

/-- Its group structure (`ClosedGroupPreimage.groupObject`). -/
local instance objectGroup : GrpObj (object q s) := ClosedGroupPreimage.groupObject q s

/-- The projection to `D`. -/
def ps : object q s ⟶ D := pullback.snd q s

theorem ps_isMonHom : IsMonHom (ps q s) := ClosedGroupPreimage.snd_isMonHom q s

theorem fst_isMonHom' : IsMonHom (pullback.fst q s) := ClosedGroupPreimage.fst_isMonHom q s

theorem fst_mono : Mono (pullback.fst q s) := inferInstance

variable (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])

include hk in
theorem kernel_condition : n ≫ q = (toUnit N ≫ η[D]) ≫ s := by
  rw [hk.w, Category.assoc, IsMonHom.one_hom]

/-- The kernel inclusion of the pulled-back extension. -/
def ns : N ⟶ object q s := pullback.lift n (toUnit N ≫ η[D]) (kernel_condition q s n hk)

theorem ns_fst : ns q s n hk ≫ pullback.fst q s = n := pullback.lift_fst _ _ _

theorem ns_ps : ns q s n hk ≫ ps q s = toUnit N ≫ η[D] := pullback.lift_snd _ _ _

theorem ns_isMonHom : IsMonHom (ns q s n hk) := by
  haveI := fst_isMonHom' q s
  exact GroupSchemeKernel.factor_isMonHom (pullback.fst q s) n (ns q s n hk) (ns_fst q s n hk)

/-- **The whole kernel square of the pulled-back extension.** -/
theorem ns_isPullback : IsPullback (ns q s n hk) (toUnit N) (ps q s) η[D] := by
  apply IsPullback.of_right (h₁₂ := pullback.fst q s) (v₁₃ := q) (h₂₂ := s)
  · rw [ns_fst, IsMonHom.one_hom]
    exact hk
  · exact ns_ps q s n hk
  · exact IsPullback.of_hasPullback q s

/-- **Conjugation transport** for the same kernel map, over every test object. -/
theorem conj_transport {T : Over (NaiveOrthogonal.Base (A := k))} (e : T ⟶ object q s)
    (a b : T ⟶ N)
    (h : (e ≫ pullback.fst q s) * (a ≫ n) * (e ≫ pullback.fst q s)⁻¹ = b ≫ n) :
    e * (a ≫ ns q s n hk) * e⁻¹ = b ≫ ns q s n hk := by
  haveI := fst_isMonHom' q s
  apply (cancel_mono (pullback.fst q s)).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ns_fst,
    Category.assoc, ns_fst]
  exact h

/-- Flatness passes to the projection by base change of the Scheme pullback. -/
theorem ps_flat [Flat q.left] : Flat (ps q s).left :=
  MorphismProperty.of_isPullback (P := @Flat)
    ((IsPullback.of_hasPullback q s).map (Over.forget _)) (inferInstanceAs (Flat q.left))

/-- Surjectivity passes to the projection by base change of the Scheme pullback. -/
theorem ps_surjective [Surjective q.left] : Surjective (ps q s).left :=
  MorphismProperty.of_isPullback (P := @Surjective)
    ((IsPullback.of_hasPullback q s).map (Over.forget _)) (inferInstanceAs (Surjective q.left))

end Group

section Affine

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  [IsAffine E.left] [IsAffine H.left]
  (q : E ⟶ H) [IsMonHom q] (s : AffineEtaleReduction.affine (A := k) R ⟶ H) [IsMonHom s] [Mono s]

local instance objectGroupAffine : GrpObj (object q s) := ClosedGroupPreimage.groupObject q s

/-- The pulled-back extension is affine. -/
theorem object_isAffine : IsAffine (object q s).left := by
  have hP : IsPullback (pullback.fst q s).left (pullback.snd q s).left q.left s.left :=
    (IsPullback.of_hasPullback q s).map (Over.forget _)
  haveI : IsAffine (AffineEtaleReduction.affine (A := k) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  haveI : IsAffine (pullback q.left s.left) := inferInstance
  exact IsAffine.of_isIso hP.isoPullback.hom

/-- Faithful flatness of the exact global coefficient map of the projection, from flatness and
surjectivity of the affine map. -/
theorem coefficient_faithfullyFlat [Flat q.left] [Surjective q.left] :
    (NaiveOrthogonal.globalPullback (ps q s)).toRingHom.FaithfullyFlat := by
  haveI := object_isAffine R q s
  haveI : IsAffine (AffineEtaleReduction.affine (A := k) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  haveI := ps_flat q s
  haveI := ps_surjective q s
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (ps q s).left).mp
    ⟨inferInstance, inferInstance⟩

/-- Relative coordinates: `Γ(object)` is a faithfully flat `R`-algebra. -/
theorem moduleFaithfullyFlat [Flat q.left] [Surjective q.left] :
    haveI := object_isAffine R q s
    letI := AffineExtensionCoordinates.algebra R (ps q s)
    letI := AffineExtensionCoordinates.tower R (ps q s)
    Module.FaithfullyFlat R (NaiveOrthogonal.globalRing (object q s)) := by
  haveI := object_isAffine R q s
  exact AffineExtensionCoordinates.faithfullyFlat R (ps q s) (coefficient_faithfullyFlat R q s)

/-- Relative coordinates: the projection of `affine Γ(object)` is a group map. -/
theorem projection_isMonHom' :
    haveI := object_isAffine R q s
    letI := AffineExtensionCoordinates.algebra R (ps q s)
    letI := AffineExtensionCoordinates.tower R (ps q s)
    letI := AffineExtensionCoordinates.group (object q s)
    IsMonHom (AffineGaExtensionDescent.projection (k := k) R
      (NaiveOrthogonal.globalRing (object q s))) := by
  haveI := object_isAffine R q s
  haveI := ps_isMonHom q s
  exact AffineExtensionCoordinates.projection_isMonHom R (ps q s)

local instance gaSection : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

variable (n : AdditiveGroupScheme.object k ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])

/-- For the canonical Ga kernel: whole Ga kernel square in relative coordinates, for the
same `ns`. -/
theorem ga_kernel_isPullback :
    haveI := object_isAffine R q s
    letI := AffineExtensionCoordinates.algebra R (ps q s)
    letI := AffineExtensionCoordinates.tower R (ps q s)
    letI := AffineExtensionCoordinates.group (object q s)
    IsPullback (ns q s n hk ≫ (ComponentAffine.globalIso (object q s)).hom) (toUnit _)
      (AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing (object q s)))
      η[AffineEtaleReduction.affine (A := k) R] := by
  haveI := object_isAffine R q s
  haveI := ps_isMonHom q s
  haveI := ns_isMonHom q s n hk
  exact AffineExtensionCoordinates.kernel_isPullback R (ps q s) (ns q s n hk)
    (ns_isPullback q s n hk)

end Affine

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SectionPullback
