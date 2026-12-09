import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-! A rational representative identifies its entire scheme fibre with
the identity subgroup. No commutativity or group splitting is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RationalComponentTranslation
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G C V : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj C]
  (f : G ⟶ C) [IsMonHom f] (j : V ⟶ G) [Mono j]
  (hj : j ≫ f = 1)
  (hk : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
    p ≫ f = 1 → ∃! q : X ⟶ V, q ≫ j = p)
  (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)

abbrev fibre := pullback f (a ≫ f)

omit [GrpObj G] in
theorem constant_natural {X Y : Over (NaiveOrthogonal.Base (A := k))} (g : X ⟶ Y) :
    g ≫ (toUnit Y ≫ a) = toUnit X ≫ a := by
  rw [← Category.assoc]
  congr 1
  exact Subsingleton.elim _ _

def toFibre : V ⟶ fibre f a := pullback.lift ((toUnit V ≫ a) * j) (toUnit V) (by
  rw [MonObj.mul_comp,hj,mul_one,Category.assoc])

omit [Mono j] in
theorem toFibre_inclusion : toFibre f j hj a ≫ pullback.fst f (a ≫ f) = (toUnit V ≫ a) * j :=
  pullback.lift_fst _ _ _

def difference : fibre f a ⟶ G := (toUnit (fibre f a) ≫ a)⁻¹ * pullback.fst f (a ≫ f)

theorem difference_identity : difference f a ≫ f = 1 := by
  rw [difference,MonObj.mul_comp,GrpObj.inv_comp,pullback.condition]
  have ht : pullback.snd f (a ≫ f) = toUnit (fibre f a) := Subsingleton.elim _ _
  rw [ht,Category.assoc,inv_mul_cancel]

def fromFibre : fibre f a ⟶ V := (hk _ (difference f a) (difference_identity f a)).choose

omit [Mono j] in
theorem fromFibre_inclusion : fromFibre f j hk a ≫ j = difference f a :=
  (hk _ (difference f a) (difference_identity f a)).choose_spec.1

/-- Inverse scheme maps, retaining the inclusion and left
translation order. This is an isomorphism of schemes, not of group objects. -/
def iso : V ≅ fibre f a where
  hom := toFibre f j hj a
  inv := fromFibre f j hk a
  hom_inv_id := by
    apply (cancel_mono j).mp
    rw [Category.assoc,fromFibre_inclusion,difference,MonObj.comp_mul,GrpObj.comp_inv,
      constant_natural,toFibre_inclusion,Category.id_comp,inv_mul_cancel_left]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,toFibre_inclusion,MonObj.comp_mul,constant_natural,
        fromFibre_inclusion,difference,Category.id_comp,mul_inv_cancel_left]
    · exact Subsingleton.elim _ _

theorem iso_hom_inclusion : (iso f j hj hk a).hom ≫ pullback.fst f (a ≫ f) =
    (toUnit V ≫ a) * j := toFibre_inclusion f j hj a

theorem iso_inv_inclusion : (iso f j hj hk a).inv ≫ j =
    (toUnit (fibre f a) ≫ a)⁻¹ * pullback.fst f (a ≫ f) := fromFibre_inclusion f j hk a

/-- Every base change retains the scheme isomorphism, with no
flatness, reducedness, affinity or field condition on the new base. -/
def baseChangeIso {T : Scheme.{u}} (b : T ⟶ NaiveOrthogonal.Base (A := k)) :
    (Over.pullback b).obj V ≅ (Over.pullback b).obj (fibre f a) :=
  (Over.pullback b).mapIso (iso f j hj hk a)

/-- Transport along the component equation preserves its whole inclusion. -/
theorem component_eqToIso_fst {c d : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ C}
    (h : c = d) :
    (eqToIso (congrArg (fun b => pullback f b) h)).hom ≫ pullback.fst f d =
      pullback.fst f c := by
  subst d
  simp

theorem component_eqToIso_inv_fst {c d : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ C}
    (h : c = d) :
    (eqToIso (congrArg (fun b => pullback f b) h)).inv ≫ pullback.fst f c =
      pullback.fst f d := by
  subst d
  simp

/-- The same translation iso targets a specified component,using the
proved component equation rather than changing the fibre or supplying a model. -/
def isoOfComponent (c : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ C)
    (hc : a ≫ f = c) : V ≅ pullback f c :=
  iso f j hj hk a ≪≫ eqToIso (congrArg (fun b => pullback f b) hc)

theorem isoOfComponent_hom_inclusion
    (c : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ C) (hc : a ≫ f = c) :
    (isoOfComponent f j hj hk a c hc).hom ≫ pullback.fst f c =
      (toUnit V ≫ a) * j := by
  rw [isoOfComponent,Iso.trans_hom,Category.assoc,component_eqToIso_fst f hc,
    iso_hom_inclusion]

theorem isoOfComponent_inv_inclusion
    (c : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ C) (hc : a ≫ f = c) :
    (isoOfComponent f j hj hk a c hc).inv ≫ j =
      (toUnit (pullback f c) ≫ a)⁻¹ * pullback.fst f c := by
  rw [isoOfComponent,Iso.trans_inv,Category.assoc,iso_inv_inclusion,
    MonObj.comp_mul,GrpObj.comp_inv,constant_natural,component_eqToIso_inv_fst f hc]
end LocalDensityMass.RationalComponentTranslation
