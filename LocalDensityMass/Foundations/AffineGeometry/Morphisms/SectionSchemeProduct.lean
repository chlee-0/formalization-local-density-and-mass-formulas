import LocalDensityMass.Geometry.Components.RationalDescent.RationalComponentTranslation

/-! An ordinary scheme section gives a scheme product with the identity kernel. Neither commutativity nor a group section is needed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SectionSchemeProduct
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G C V : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj C]
  (f : G ⟶ C) [IsMonHom f] (j : V ⟶ G) [Mono j]
  (hj : j ≫ f = 1)
  (hk : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
    p ≫ f = 1 → ∃! q : X ⟶ V, q ≫ j = p)
  (s : C ⟶ G) (hs : s ≫ f = 𝟙 C)

def difference : G ⟶ G := (f ≫ s)⁻¹ * 𝟙 G

include hs in
theorem difference_identity : difference f s ≫ f = 1 := by
  rw [difference,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,hs,Category.comp_id,Category.id_comp,inv_mul_cancel]

def retract : G ⟶ V := (hk G (difference f s) (difference_identity f s hs)).choose

omit [Mono j] in
theorem retract_inclusion : retract f j hk s hs ≫ j = difference f s :=
  (hk G (difference f s) (difference_identity f s hs)).choose_spec.1

def multiplication : V ⊗ C ⟶ G := (snd _ _ ≫ s) * (fst _ _ ≫ j)

omit [Mono j] in
include hj hs in
theorem multiplication_projection : multiplication j s ≫ f = snd _ _ := by
  rw [multiplication,MonObj.mul_comp,Category.assoc,hs,Category.comp_id,Category.assoc,hj,MonObj.comp_one,mul_one]

/-- Inverse maps of schemes, with left correction order.
The section is an ordinary morphism and the group may be noncommutative. -/
def iso : V ⊗ C ≅ G where
  hom := multiplication j s
  inv := lift (retract f j hk s hs) f
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,lift_fst,Category.id_comp]
      apply (cancel_mono j).mp
      rw [Category.assoc,retract_inclusion,difference,MonObj.comp_mul,GrpObj.comp_inv,
        Category.comp_id,← Category.assoc,multiplication_projection f j hj s hs,multiplication]
      exact inv_mul_cancel_left _ _
    · simp only [Category.assoc,lift_snd,Category.id_comp,multiplication_projection f j hj s hs]
  inv_hom_id := by
    rw [multiplication,MonObj.comp_mul,← Category.assoc,← Category.assoc,lift_snd,lift_fst,
      retract_inclusion,difference,mul_inv_cancel_left]

theorem iso_hom : (iso f j hj hk s hs).hom = (snd _ _ ≫ s) * (fst _ _ ≫ j) := rfl

theorem iso_inv_projection : (iso f j hj hk s hs).inv ≫ snd _ _ = f := lift_snd _ _

theorem iso_inv_inclusion : (iso f j hj hk s hs).inv ≫ fst _ _ ≫ j = (f ≫ s)⁻¹ * 𝟙 G := by
  rw [← Category.assoc]
  change (lift (retract f j hk s hs) f ≫ fst _ _) ≫ j = _
  rw [lift_fst,retract_inclusion]
  rfl

def points (X : Over (NaiveOrthogonal.Base (A := k))) :
    ((X ⟶ V) × (X ⟶ C)) ≃ (X ⟶ G) where
  toFun p := lift p.1 p.2 ≫ (iso f j hj hk s hs).hom
  invFun p := ((p ≫ (iso f j hj hk s hs).inv) ≫ fst _ _,(p ≫ (iso f j hj hk s hs).inv) ≫ snd _ _)
  left_inv p := by
    dsimp only
    simp only [Category.assoc,Iso.hom_inv_id_assoc,lift_fst,lift_snd,Prod.mk.eta]
  right_inv p := by
    dsimp only
    rw [lift_comp_fst_snd,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem points_value (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ V) (q : X ⟶ C) :
    points f j hj hk s hs X (p,q) = (q ≫ s) * (p ≫ j) := by
  change lift p q ≫ (iso f j hj hk s hs).hom = _
  rw [iso_hom,MonObj.comp_mul,← Category.assoc,← Category.assoc,lift_snd,lift_fst]

theorem points_natural {X Y : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ Y)
    (p : Y ⟶ V) (q : Y ⟶ C) :
    points f j hj hk s hs X (h ≫ p,h ≫ q) = h ≫ points f j hj hk s hs Y (p,q) := by
  change lift (h ≫ p) (h ≫ q) ≫ _ = h ≫ (lift p q ≫ _)
  rw [← comp_lift,Category.assoc]

def baseChangeIso {T : Scheme.{u}} (b : T ⟶ NaiveOrthogonal.Base (A := k)) :
    (Over.pullback b).obj (V ⊗ C) ≅ (Over.pullback b).obj G :=
  (Over.pullback b).mapIso (iso f j hj hk s hs)
end LocalDensityMass.SectionSchemeProduct
