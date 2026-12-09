import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Whole reduced-factorization through closed subschemes.
The orbit closure is a vanishing-ideal subscheme, not a quotient target.
No locally closed orbit, covering, flatness or projective object is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
universe u
namespace LocalDensityMass.ReducedOrbitClosure
open Scheme Scheme.IdealSheafData
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For a reduced source, the whole kernel is the closure's vanishing ideal. -/
theorem ker_eq_vanishingIdeal [IsReduced X] :
    f.ker = vanishingIdeal (.closure (Set.range f)) := by
  have h := map_vanishingIdeal f (⊤ : TopologicalSpace.Closeds X)
  simpa only [vanishingIdeal_top, nilradical_eq_bot, map_bot,
    TopologicalSpace.Closeds.coe_top, Set.image_univ] using h

/-- Topological image containment gives the whole ideal inclusion, using reducedness. -/
theorem ideal_le_ker [IsReduced X] (I : Y.IdealSheafData)
    (h : Set.range f ⊆ (I.support : Set Y)) : I ≤ f.ker := by
  rw [ker_eq_vanishingIdeal]
  apply le_support_iff_le_vanishingIdeal.mp
  exact closure_minimal h I.support.isClosed

/-- Closed-subscheme lift, with no reducedness assumption on the receiver of a test. -/
def lift [IsReduced X] (I : Y.IdealSheafData)
    (h : Set.range f ⊆ (I.support : Set Y)) : X ⟶ I.subscheme :=
  IsClosedImmersion.lift I.subschemeι f (by simpa using ideal_le_ker f I h)

@[reassoc (attr := simp)]
theorem lift_ι [IsReduced X] (I : Y.IdealSheafData)
    (h : Set.range f ⊆ (I.support : Set Y)) : lift f I h ≫ I.subschemeι = f :=
  IsClosedImmersion.lift_fac _ _ _

theorem lift_unique [IsReduced X] (I : Y.IdealSheafData)
    (h : Set.range f ⊆ (I.support : Set Y)) (q : X ⟶ I.subscheme)
    (hq : q ≫ I.subschemeι = f) : q = lift f I h := by
  apply (cancel_mono I.subschemeι).mp
  rw [hq, lift_ι]

/-- The canonical ideal of the entire scheme-point orbit closure. -/
def ideal : Y.IdealSheafData := vanishingIdeal (.closure (Set.range f))

def object : Scheme.{u} := (ideal f).subscheme

def inclusion : object f ⟶ Y := (ideal f).subschemeι

theorem closed_inclusion (I : Y.IdealSheafData) : IsClosedImmersion I.subschemeι := inferInstance

instance inclusion_closed : IsClosedImmersion (inclusion f) := closed_inclusion (ideal f)

theorem inclusion_range : Set.range (inclusion f) = closure (Set.range f) := by
  exact (ideal f).range_subschemeι.trans (by simp [ideal])

/-- The vanishing-ideal structure is reduced, by its affine quotient cover. -/
theorem vanishing_subscheme_reduced (Z : TopologicalSpace.Closeds Y) :
    IsReduced (vanishingIdeal Z).subscheme := by
  let I := vanishingIdeal Z
  letI : ∀ U, IsReduced (I.subschemeCover.openCover.X U) := fun U => by
    change Y.affineOpens at U
    change IsReduced (Spec (CommRingCat.of (Γ(Y, U) ⧸ I.ideal U)))
    letI : _root_.IsReduced (Γ(Y, U) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp
        (PrimeSpectrum.isRadical_vanishingIdeal _)
    infer_instance
  exact IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

instance object_reduced : IsReduced (object f) := vanishing_subscheme_reduced _

/-- The whole morphism, not merely its points, factors through the closure. -/
def factor [IsReduced X] : X ⟶ object f := lift f (ideal f) (by
  simpa [ideal] using (subset_closure : Set.range f ⊆ closure (Set.range f)))

@[reassoc (attr := simp)]
theorem factor_inclusion [IsReduced X] : factor f ≫ inclusion f = f := lift_ι _ _ _

/-- Composition with an arbitrary scheme test retains the entire old morphism. -/
theorem factor_on_tests [IsReduced X] {T : Scheme.{u}} (p : T ⟶ X) :
    (p ≫ factor f) ≫ inclusion f = p ≫ f := by rw [Category.assoc, factor_inclusion]

theorem factor_unique [IsReduced X] (q : X ⟶ object f)
    (hq : q ≫ inclusion f = f) : q = factor f := lift_unique _ _ _ q hq

variable (b : Y ≅ Y) (hb : b.hom '' closure (Set.range f) = closure (Set.range f))

include hb in
theorem ideal_map : (ideal f).map b.hom = ideal f := by
  unfold ideal
  rw [map_vanishingIdeal]
  change vanishingIdeal (.closure (b.hom '' closure (Set.range f))) = _
  rw [hb]
  apply congrArg vanishingIdeal
  apply TopologicalSpace.Closeds.ext
  exact closure_closure

/-- Restriction of an ambient automorphism to the closed subscheme. -/
def translation : object f ⟶ object f :=
  subschemeMap (ideal f) (ideal f) b.hom (ideal_map f b hb).ge

@[reassoc (attr := simp)]
theorem translation_inclusion : translation f b hb ≫ inclusion f = inclusion f ≫ b.hom :=
  subschemeMap_subschemeι _ _ _ _

include hb in
theorem inverse_stable : b.inv '' closure (Set.range f) = closure (Set.range f) := by
  have he : b.inv '' (b.hom '' closure (Set.range f)) = closure (Set.range f) := by
    rw [← Set.image_comp]
    have hi : (b.inv ∘ b.hom) = id :=
      funext fun y => congrArg (fun t : Y ⟶ Y => t y) b.hom_inv_id
    rw [hi, Set.image_id]
  rwa [hb] at he

/-- Both inverse equations hold in schemes, retaining the inclusion. -/
def translationIso : object f ≅ object f where
  hom := translation f b hb
  inv := translation f b.symm (inverse_stable f b hb)
  hom_inv_id := by
    apply (cancel_mono (inclusion f)).mp
    simp only [Category.assoc, translation_inclusion, Category.id_comp]
    rw [← Category.assoc, translation_inclusion, Category.assoc, Iso.symm_hom, b.hom_inv_id,
      Category.comp_id]
  inv_hom_id := by
    apply (cancel_mono (inclusion f)).mp
    simp only [Category.assoc, translation_inclusion, Category.id_comp]
    rw [← Category.assoc, translation_inclusion, Category.assoc, Iso.symm_hom, b.inv_hom_id,
      Category.comp_id]

theorem translationIso_inclusions :
    (translationIso f b hb).hom ≫ inclusion f = inclusion f ≫ b.hom ∧
    (translationIso f b hb).inv ≫ inclusion f = inclusion f ≫ b.inv :=
  ⟨translation_inclusion f b hb, translation_inclusion f b.symm (inverse_stable f b hb)⟩

variable (a : X ≅ X) (heq : a.hom ≫ f = f ≫ b.hom)
include heq in
/-- Whole equivariance descends to the factor by Mono cancellation. -/
theorem factor_equivariant [IsReduced X] :
    a.hom ≫ factor f = factor f ≫ (translationIso f b hb).hom := by
  apply (cancel_mono (inclusion f)).mp
  simp only [Category.assoc, factor_inclusion, translationIso, translation_inclusion]
  rw [← Category.assoc, factor_inclusion]
  exact heq

end LocalDensityMass.ReducedOrbitClosure
