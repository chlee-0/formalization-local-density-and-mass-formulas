import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleOrbitOpen
import LocalDensityMass.Foundations.GroupSchemes.ReducedOrbitClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagAffineSlice

/-! The closed subgroup orbit in one stable affine chart is fixed. -/

noncomputable section

universe u

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StableChartOrbitFixed

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

/-- A closed orbit range inside an affine open has affine reduced closure. -/
theorem isAffine_reducedOrbitClosure {B : Scheme.{u}} {X Y : Over B}
    (f : X ⟶ Y) (U : Y.left.Opens) (haff : IsAffineOpen U)
    (hc : IsClosed (Set.range f.left)) (hs : Set.range f.left ⊆ (U : Set Y.left)) :
    IsAffine (ReducedOrbitClosure.object f.left) := by
  let i := ReducedOrbitClosure.inclusion f.left
  have hr : Set.range i ⊆ (U : Set Y.left) := by
    dsimp [i]
    rw [ReducedOrbitClosure.inclusion_range, hc.closure_eq]
    exact hs
  let N : Over B := Over.mk (i ≫ Y.hom)
  let inc : N ⟶ Y := Over.homMk i rfl
  let l := OpenFactor.lift inc U hr
  have hl : l.left ≫ U.ι = i :=
    congrArg (fun g => g.left) (OpenFactor.lift_inclusion inc U hr)
  let : IsAffine (OpenFactor.object U).left := haff
  let : IsClosedImmersion (l.left ≫ U.ι) := by
    rw [hl]
    exact ReducedOrbitClosure.inclusion_closed f.left
  let : IsClosedImmersion l.left := IsClosedImmersion.of_comp l.left U.ι
  exact isAffine_of_isAffineHom l.left

section Proper

variable {k : Type u} [Field k] [IsAlgClosed k]
  {L Y : Over (NaiveOrthogonal.Base (A := k))} [GrpObj L]
  [IsAffine L.left] [IsReduced L.left] [ConnectedSpace L.left] [IsProper Y.hom]

/-- The orbit morphism is the scheme constant at its unit image. -/
theorem constant_of_closed_range_in_affine_open (f : L ⟶ Y) (U : Y.left.Opens) (haff : IsAffineOpen U)
    (hc : IsClosed (Set.range f.left)) (hs : Set.range f.left ⊆ (U : Set Y.left)) :
    f = toUnit L ≫ η[L] ≫ f := by
  let i := ReducedOrbitClosure.inclusion f.left
  let N : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (i ≫ Y.hom)
  let inc : N ⟶ Y := Over.homMk i rfl
  let l : L ⟶ N := Over.homMk (ReducedOrbitClosure.factor f.left) (by
    change ReducedOrbitClosure.factor f.left ≫ (i ≫ Y.hom) = L.hom
    rw [← Category.assoc, ReducedOrbitClosure.factor_inclusion]
    exact f.w)
  have hl : l ≫ inc = f := Over.OverMorphism.ext (ReducedOrbitClosure.factor_inclusion f.left)
  let : IsAffine N.left := isAffine_reducedOrbitClosure f U haff hc hs
  let : IsClosedImmersion inc.left := ReducedOrbitClosure.inclusion_closed f.left
  have hsub : Set.range f.left ⊆ Set.range inc.left := by
    change _ ⊆ Set.range (ReducedOrbitClosure.inclusion f.left)
    rw [ReducedOrbitClosure.inclusion_range, hc.closure_eq]
  have hunit : η[L] ≫ f = (η[L] ≫ l) ≫ inc := by
    rw [Category.assoc, hl]
  simpa only [Category.assoc, hl] using
    ProperAffineFixedSlice.whole_constant inc f (η[L] ≫ l) hunit hsub

end Proper

section Left

variable {k H Q : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [Algebra k H] [CommRing Q] [Algebra k Q]
  {Y : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj (affine (A := k) H)] [MonObj (affine (A := k) Q)]
  [IsReduced (affine (A := k) H).left]
  [ConnectedSpace (affine (A := k) H).left] [IsProper Y.hom]

/-- A closed left orbit on a stable affine chart containing its base point is wholly constant.
The orbit is the pair of the subgroup map and the constant rational point. -/
theorem constant_leftOrbit_of_stableAffineChart
    (a : affine (A := k) Q ⊗ Y ⟶ Y) (j : affine (A := k) H ⟶ affine (A := k) Q)
    [IsMonHom j] (x : affine (A := k) k ⟶ Y) (U : Y.left.Opens) (haff : IsAffineOpen U)
    (hunit : (η[affine (A := k) Q] ▷ Y) ≫ a = (λ_ Y).hom)
    (hstable : a.left ⁻¹ᵁ U = (snd (affine (A := k) Q) Y).left ⁻¹ᵁ U)
    (hx : x.left (IsLocalRing.closedPoint k) ∈ U)
    (hc : IsClosed (Set.range
      (lift j (affineMap (Algebra.ofId k H) ≫ x) ≫ a).left)) :
    lift j (affineMap (Algebra.ofId k H) ≫ x) ≫ a =
      affineMap (Algebra.ofId k H) ≫ x := by
  let p : affine (A := k) H ⟶ affine (A := k) k := affineMap (Algebra.ofId k H)
  let f := lift j (p ≫ x) ≫ a
  let : IsAffine (affine (A := k) H).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of H)))
  change f = p ≫ x
  have hsub : Set.range f.left ⊆ (U : Set Y.left) := by
    rintro _ ⟨q, rfl⟩
    change (lift j (p ≫ x)).left q ∈ a.left ⁻¹ᵁ U
    rw [hstable]
    change (lift j (p ≫ x) ≫ snd _ _).left q ∈ U
    rw [lift_snd]
    have hq : p.left q = IsLocalRing.closedPoint k := by
      change (_ : PrimeSpectrum k) = _
      exact Subsingleton.elim _ _
    change x.left (p.left q) ∈ U
    rwa [hq]
  have hf := constant_of_closed_range_in_affine_open f U haff hc hsub
  let e := ConnectedOpenGroupImage.baseIso (k := k)
  have hp : toUnit (affine (A := k) H) ≫ e.inv = p := by
    apply (cancel_mono e.hom).mp
    exact Subsingleton.elim _ _
  have he : η[affine (A := k) H] ≫ p = e.inv := by
    apply (cancel_mono e.hom).mp
    exact Subsingleton.elim _ _
  have hη : η[affine (A := k) H] ≫ f = e.inv ≫ x := by
    rw [show f = lift j (p ≫ x) ≫ a from rfl, ← Category.assoc, comp_lift,
      IsMonHom.one_hom, ← Category.assoc, he]
    have hpair : lift (𝟙 _) (e.inv ≫ x) ≫ (η[affine (A := k) Q] ▷ Y) =
        lift η[affine (A := k) Q] (e.inv ≫ x) := by
      rw [lift_whiskerRight, Category.id_comp]
    rw [← hpair, Category.assoc, hunit]
    exact lift_snd _ _
  calc
    f = toUnit (affine (A := k) H) ≫ (η[affine (A := k) H] ≫ f) := hf
    _ = p ≫ x := by rw [hη, ← Category.assoc, hp]

end Left

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StableChartOrbitFixed
