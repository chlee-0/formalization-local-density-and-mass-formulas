import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-! The right torsor comparison for a fibre of a group map.
The identity subgroup is specified by its whole all-test kernel property.
No rational representative or splitting is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupComponentFibreTorsor
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G C V : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj C]
  (f : G ⟶ C) [IsMonHom f] (j : V ⟶ G) [Mono j]
  (hj : j ≫ f = 1)
  (hk : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
    p ≫ f = 1 → ∃! q : X ⟶ V, q ≫ j = p)
  (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ C)

abbrev fibre := pullback f a

/-- Right multiplication preserves the fibre, without a point on it. -/
def action : fibre f a ⊗ V ⟶ fibre f a :=
  pullback.lift ((fst _ _ ≫ pullback.fst f a) * (snd _ _ ≫ j))
    (fst _ _ ≫ pullback.snd f a) (by
      rw [MonObj.mul_comp,Category.assoc,Category.assoc,hj,MonObj.comp_one,mul_one,
        pullback.condition,Category.assoc])

theorem action_inclusion : action f j hj a ≫ pullback.fst f a =
    (fst _ _ ≫ pullback.fst f a) * (snd _ _ ≫ j) := pullback.lift_fst _ _ _

/-- The unit of the subgroup acts as identity on every scheme test. -/
theorem action_unit [GrpObj V] [IsMonHom j]
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ fibre f a) :
    lift p (1 : X ⟶ V) ≫ action f j hj a = p := by
  apply pullback.hom_ext
  · rw [Category.assoc,action_inclusion,MonObj.comp_mul,
      ← Category.assoc,← Category.assoc,lift_fst,lift_snd,MonObj.one_comp,mul_one]
  · exact Subsingleton.elim _ _

/-- Associativity of the subgroup multiplication, retaining right order. -/
theorem action_assoc [GrpObj V] [IsMonHom j]
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ fibre f a)
    (v w : X ⟶ V) :
    lift (lift p v ≫ action f j hj a) w ≫ action f j hj a =
      lift p (v*w) ≫ action f j hj a := by
  apply pullback.hom_ext
  · simp only [Category.assoc,action_inclusion,MonObj.comp_mul]
    simp only [← Category.assoc,lift_fst,lift_snd]
    rw [Category.assoc,action_inclusion,MonObj.comp_mul,
      ← Category.assoc,← Category.assoc,lift_fst,lift_snd,MonObj.mul_comp,mul_assoc]
  · exact Subsingleton.elim _ _

/-- Whole difference of the two fibre points. -/
def difference : fibre f a ⊗ fibre f a ⟶ G :=
  (fst _ _ ≫ pullback.fst f a)⁻¹ * (snd _ _ ≫ pullback.fst f a)

theorem difference_identity : difference f a ≫ f = 1 := by
  rw [difference,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,Category.assoc,
    pullback.condition]
  have h : fst (fibre f a) (fibre f a) ≫ pullback.snd f a =
      snd (fibre f a) (fibre f a) ≫ pullback.snd f a := Subsingleton.elim _ _
  rw [← Category.assoc,← Category.assoc,h,inv_mul_cancel]

def differenceLift : fibre f a ⊗ fibre f a ⟶ V :=
  (hk _ (difference f a) (difference_identity f a)).choose

theorem differenceLift_inclusion : differenceLift f j hk a ≫ j = difference f a :=
  (hk _ (difference f a) (difference_identity f a)).choose_spec.1

def fromPair : fibre f a ⊗ fibre f a ⟶ fibre f a ⊗ V :=
  lift (fst _ _) (differenceLift f j hk a)

theorem fromPair_fst : fromPair f j hk a ≫ fst _ _ = fst _ _ := lift_fst _ _

theorem fromPair_difference : fromPair f j hk a ≫ snd _ _ ≫ j = difference f a := by
  rw [← Category.assoc]
  exact (congrArg (fun p => p ≫ j) (lift_snd _ _)).trans (differenceLift_inclusion f j hk a)

def toPair : fibre f a ⊗ V ⟶ fibre f a ⊗ fibre f a :=
  lift (fst _ _) (action f j hj a)

theorem toPair_fst : toPair f j hj a ≫ fst _ _ = fst _ _ := lift_fst _ _

theorem toPair_snd_inclusion : toPair f j hj a ≫ snd _ _ ≫ pullback.fst f a =
    (fst _ _ ≫ pullback.fst f a) * (snd _ _ ≫ j) := by
  rw [← Category.assoc]
  exact (congrArg (fun p => p ≫ pullback.fst f a) (lift_snd _ _)).trans (action_inclusion f j hj a)

/-- (x,u) maps to (x,xu), with the inverse (x,y) mapping to (x,x⁻¹y). -/
def iso : fibre f a ⊗ V ≅ fibre f a ⊗ fibre f a where
  hom := toPair f j hj a
  inv := fromPair f j hk a
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,fromPair_fst,toPair_fst,Category.id_comp]
    · apply (cancel_mono j).mp
      rw [Category.assoc,Category.assoc,fromPair_difference,difference,
        MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,
        toPair_fst,Category.assoc,toPair_snd_inclusion,Category.id_comp]
      exact inv_mul_cancel_left _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,toPair_fst,fromPair_fst,Category.id_comp]
    · apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc,toPair_snd_inclusion,MonObj.comp_mul,
          ← Category.assoc,← Category.assoc,fromPair_fst,
          Category.assoc,fromPair_difference,difference,Category.id_comp]
        exact mul_inv_cancel_left _ _
      · exact Subsingleton.elim _ _

theorem iso_fst : (iso f j hj hk a).hom ≫ fst _ _ = fst _ _ := lift_fst _ _
theorem iso_snd : (iso f j hj hk a).hom ≫ snd _ _ = action f j hj a := lift_snd _ _
theorem iso_inv_difference : (iso f j hj hk a).inv ≫ snd _ _ ≫ j = difference f a :=
  fromPair_difference f j hk a

include hk in
/-- Equal component values yield a unique right identity difference
on arbitrary scheme tests, including nonreduced tests. -/
theorem unique_difference (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ G) (h : p ≫ f = q ≫ f) :
    ∃! v : X ⟶ V, p * (v ≫ j) = q := by
  have hd : (p⁻¹*q) ≫ f = 1 := by
    rw [MonObj.mul_comp,GrpObj.inv_comp,h,inv_mul_cancel]
  obtain ⟨v,hv,uniq⟩ := hk X (p⁻¹*q) hd
  refine ⟨v,?_,?_⟩
  · change p * (v ≫ j) = q
    rw [hv,mul_inv_cancel_left]
  · intro w hw
    exact uniq w ((eq_inv_mul_iff_mul_eq).mpr hw)

/-- The comparison and its inverse survive arbitrary scheme base change. -/
def baseChangeIso {T : Scheme.{u}} (b : T ⟶ NaiveOrthogonal.Base (A := k)) :
    (Over.pullback b).obj (fibre f a ⊗ V) ≅
      (Over.pullback b).obj (fibre f a ⊗ fibre f a) :=
  (Over.pullback b).mapIso (iso f j hj hk a)
end LocalDensityMass.GroupComponentFibreTorsor
