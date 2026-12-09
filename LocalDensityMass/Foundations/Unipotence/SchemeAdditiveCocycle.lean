import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup

/-! Whole normalized symmetric additive cocycle equations on every scheme.
This formulation is proved for the descended defect at the source terminal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.SchemeAdditiveCocycle
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance cocycleGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
  (c : H ⊗ H ⟶ AdditiveGroupScheme.object k)

def value {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ H) :
    X ⟶ AdditiveGroupScheme.object k := lift p q ≫ c

theorem value_comp {X Y : Over (NaiveOrthogonal.Base (A := k))} (a : Y ⟶ X) (p q : X ⟶ H) :
    a ≫ value c p q = value c (a ≫ p) (a ≫ q) := by
  rw [value,value,← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc,lift_fst,lift_snd]

theorem value_projections : value c (fst H H) (snd H H) = c := by
  rw [value,show lift (fst H H) (snd H H) = 𝟙 _ from by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst,lift_snd,Category.id_comp],Category.id_comp]

/-- All equations retain arbitrary schemes and the whole group laws. -/
structure Normalized : Prop where
  one_left : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H), value c 1 p = 1
  one_right : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H), value c p 1 = 1
  symmetric : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ H), value c p q = value c q p
  cocycle : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q r : X ⟶ H),
    value c p q * value c (p*q) r = value c q r * value c p (q*r)
end LocalDensityMass.SchemeAdditiveCocycle
