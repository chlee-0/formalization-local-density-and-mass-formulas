import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u

namespace LocalDensityMass.PointedOrbitFibre
attribute [local instance] Over.cartesianMonoidalCategory
variable {B : Scheme.{u}} {G S Y : Over B} [GrpObj G]
  (j : S ⟶ G) [Mono j] (f : G ⟶ Y)
  (hF : ∀ (X : Over B) (a : X ⟶ G),
    (∃! c : X ⟶ S, c ≫ j = a) ↔ a ≫ f = (1 : X ⟶ G) ≫ f)

include hF

/-- The literal whole stabilizer is the actual fibre at the original group unit. -/
theorem square : IsPullback j (toUnit S) f (η[G] ≫ f) := by
  have hj : j ≫ f = (toUnit S) ≫ (η[G] ≫ f) := by
    have hh := (hF S j).mp ⟨𝟙 S, Category.id_comp j, fun c hc =>
      (cancel_mono j).mp (hc.trans (Category.id_comp j).symm)⟩
    simpa only [CategoryTheory.Hom.one_def,Category.assoc] using hh
  refine IsPullback.mk' hj (by intros T φ φ' h _; exact (cancel_mono j).mp h) ?_
  intro X a b hab
  have ha : a ≫ f = (1 : X ⟶ G) ≫ f := by
    have hb : b = toUnit X := Subsingleton.elim _ _
    simpa only [hb,CategoryTheory.Hom.one_def,Category.assoc] using hab
  obtain ⟨c,hc,_⟩ := (hF X a).mpr ha
  exact ⟨c,hc,Subsingleton.elim _ _⟩

/-- Both inverse maps compare the whole native fibre, without choosing a different lift. -/
def iso : S.left ≅ pullback f.left (η[G] ≫ f).left :=
  ((square j f hF).map (Over.forget B)).isoPullback

/-- All four native triangles retain the original inclusion and scalar projection. -/
theorem projections :
    (iso j f hF).hom ≫ pullback.fst _ _ = j.left ∧
    (iso j f hF).hom ≫ pullback.snd _ _ = (toUnit S).left ∧
    (iso j f hF).inv ≫ j.left = pullback.fst _ _ ∧
    (iso j f hF).inv ≫ (toUnit S).left = pullback.snd _ _ := by
  exact ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_fst _,IsPullback.isoPullback_inv_snd _⟩

variable [GrpObj S] [IsMonHom j]
/-- The SAME stabilizer group unit maps to the literal original rational fibre unit. -/
theorem unit : η[S].left ≫ (iso j f hF).hom =
    pullback.lift η[G].left (𝟙 B) (by
      change η[G].left ≫ f.left = 𝟙 B ≫ (η[G].left ≫ f.left)
      rw [Category.id_comp]) := by
  apply pullback.hom_ext
  · rw [Category.assoc,(projections j f hF).1,pullback.lift_fst]
    exact congrArg (fun z => z.left) (IsMonHom.one_hom j)
  · rw [Category.assoc,(projections j f hF).2.1,pullback.lift_snd]
    exact congrArg (fun z : 𝟙_ (Over B) ⟶ 𝟙_ (Over B) => z.left)
      (Subsingleton.elim (η[S] ≫ toUnit S) (𝟙 _))

end LocalDensityMass.PointedOrbitFibre
