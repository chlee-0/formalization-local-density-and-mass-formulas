import LocalDensityMass.Foundations.FlatDescent.GraphChartMorphismDescent
import LocalDensityMass.Foundations.GroupSchemes.OrbitAtlasRelation
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup

/-! Whole factorization through closed incidence on two independent test covers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u v
namespace LocalDensityMass.GraphChartMorphismDescent

/-- Two different parameter spaces retain whole tests and both cover maps. -/
theorem factor_of_two_maps {B : Scheme.{u}} {I J : Type v} {P Q E S X : Over B}
    (U : I → Over B) (j : ∀ i, U i ⟶ P) [∀ i, IsOpenImmersion (j i).left]
    (cover : ∀ x : P.left, ∃ i, ∃ y : (U i).left, (j i).left y = x)
    (V : J → Over B) (k : ∀ t, V t ⟶ Q) [∀ t, IsOpenImmersion (k t).left]
    (cover' : ∀ x : Q.left, ∃ t, ∃ y : (V t).left, (k t).left y = x)
    (inc : S ⟶ E) [Mono inc] (a : X ⟶ E) (x : X ⟶ P) (y : X ⟶ Q)
    (hl : ∀ (T : Over B) (i : I) (t : J) (p : T ⟶ U i) (q : T ⟶ V t) (f : T ⟶ X),
      p ≫ j i = f ≫ x → q ≫ k t = f ≫ y → ∃ s : T ⟶ S, s ≫ inc = f ≫ a) :
    ∃! s : X ⟶ S, s ≫ inc = a := by
  apply OrbitAtlasRelation.factorOver_of_cover inc a (testCover U j cover X x)
  intro i
  let Y := testPiece U j cover X x i
  let e := testInclusion U j cover X x i
  let p := testToOpen U j cover X x i
  have hp : p ≫ j i = e ≫ x := testToOpen_fac U j cover X x i
  apply ExistsUnique.exists
  apply OrbitAtlasRelation.factorOver_of_cover inc (e ≫ a) (testCover V k cover' Y (e ≫ y))
  intro t
  let T := testPiece V k cover' Y (e ≫ y) t
  let f := testInclusion V k cover' Y (e ≫ y) t
  let q := testToOpen V k cover' Y (e ≫ y) t
  have hq : q ≫ k t = f ≫ e ≫ y := testToOpen_fac V k cover' Y (e ≫ y) t
  obtain ⟨s,hs⟩ := hl T i t (f ≫ p) q (f ≫ e)
    (by simpa only [Category.assoc] using congrArg (fun z => f ≫ z) hp)
    (by simpa only [Category.assoc] using hq)
  refine ⟨s,?_⟩
  change s ≫ inc = f ≫ e ≫ a
  simpa only [Category.assoc] using hs
end LocalDensityMass.GraphChartMorphismDescent

namespace LocalDensityMass.GraphChartMorphismDescent
open MonoidalCategory CartesianMonoidalCategory
/-- Exact every-test values of simultaneous regular maps in a cartesian product. -/
theorem simultaneous_tests {C : Type u} [Category C] [CartesianMonoidalCategory C]
    {E A B X : C} (a : E ⊗ A ⟶ A) (b : E ⊗ B ⟶ B) (g : X ⟶ E) (z : X ⟶ A ⊗ B) :
    lift g z ≫ lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ a)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ b) =
    lift (lift g (z ≫ fst _ _) ≫ a) (lift g (z ≫ snd _ _) ≫ b) := by
  simp only [comp_lift,← Category.assoc,lift_fst,lift_snd]
end LocalDensityMass.GraphChartMorphismDescent
