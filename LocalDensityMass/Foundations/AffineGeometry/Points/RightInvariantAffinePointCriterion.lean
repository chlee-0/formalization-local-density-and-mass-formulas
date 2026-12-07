import LocalDensityMass.Foundations.AffineGeometry.Coordinates.RightInvariantAffineCoordinates
import LocalDensityMass.Foundations.Representations.AffineRegularPointRepresentation

/-! Exact coefficient tests for the right-action equalizer.
The reverse direction uses the whole coordinate algebra of the product. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.RightInvariantAffinePointCriterion
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]

/-- Evaluation in the receiving algebra, before any imported parents. -/
def evaluate (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left]
    (B : Type u) [CommRing B] [Algebra k B]
    (g : AffineEtaleReduction.affine (A := k) B ⟶ G) :
    NaiveOrthogonal.globalRing G →ₐ[k] B :=
  AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
    (g ≫ (ComponentAffine.globalIso G).hom)

/-- The coefficient map respects the global pullback. -/
theorem evaluate_comp {G E : Over (NaiveOrthogonal.Base (A := k))}
    [IsAffine G.left] [IsAffine E.left] (f : G ⟶ E)
    {B : Type u} [CommRing B] [Algebra k B]
    (g : AffineEtaleReduction.affine (A := k) B ⟶ G) :
    evaluate E B (g ≫ f) = (evaluate G B g).comp (NaiveOrthogonal.globalPullback f) := by
  unfold evaluate
  rw [Category.assoc, ← AffineFieldFlat.coordinate_square f, ← Category.assoc]
  exact AffineGlobalCoordinates.coordinates_postcomp _ _

/-- All receiving-algebra points detect the whole literal right-invariant algebra. -/
theorem mem_invariants_iff {G N : Over (NaiveOrthogonal.Base (A := k))}
    [IsAffine G.left] [IsAffine N.left] [GrpObj G] (j : N ⟶ G)
    (a : NaiveOrthogonal.globalRing G) :
    a ∈ RightInvariantAffine.invariants j ↔
      ∀ (B : Type u) [CommRing B] [Algebra k B]
        (g : AffineEtaleReduction.affine (A := k) B ⟶ G)
        (n : AffineEtaleReduction.affine (A := k) B ⟶ N),
        evaluate G B (g * (n ≫ j)) a = evaluate G B g a := by
  letI : IsAffine (G ⊗ N).left := by
    change IsAffine (Limits.pullback G.hom N.hom)
    letI : IsAffine (NaiveOrthogonal.Base (A := k)) :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
    letI : IsAffineHom N.hom := isAffineHom_of_isAffine _
    exact isAffine_of_isAffineHom (Limits.pullback.fst G.hom N.hom)
  constructor
  · intro ha B _ _ g n
    let t : AffineEtaleReduction.affine (A := k) B ⟶ G ⊗ N := lift g n
    have ht : t ≫ RightInvariantAffine.action j = g * (n ≫ j) := by
      simp only [t, RightInvariantAffine.action, MonObj.comp_mul, ← Category.assoc,
        lift_fst, lift_snd]
    have hf : t ≫ fst G N = g := lift_fst g n
    rw [← ht, ← hf, evaluate_comp, evaluate_comp]
    exact congrArg (evaluate (G ⊗ N) B t) ha
  · intro h
    let C := NaiveOrthogonal.globalRing (G ⊗ N)
    let t : AffineEtaleReduction.affine (A := k) C ⟶ G ⊗ N :=
      (ComponentAffine.globalIso (G ⊗ N)).inv
    have ht : t ≫ RightInvariantAffine.action j =
        (t ≫ fst G N) * ((t ≫ snd G N) ≫ j) := by
      simp only [RightInvariantAffine.action, MonObj.comp_mul, Category.assoc]
    have he := h C (t ≫ fst G N) (t ≫ snd G N)
    rw [← ht, evaluate_comp, evaluate_comp] at he
    have hid : evaluate (G ⊗ N) C t = AlgHom.id k C := by
      unfold evaluate t
      rw [Iso.inv_hom_id]
      exact AffineRegularPoints.coordinates_id C
    change NaiveOrthogonal.globalPullback (RightInvariantAffine.action j) a =
      NaiveOrthogonal.globalPullback (fst G N) a
    rw [hid] at he
    exact he
end LocalDensityMass.RightInvariantAffinePointCriterion
