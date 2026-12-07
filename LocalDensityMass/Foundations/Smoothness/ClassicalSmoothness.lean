import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.DualNumber

/-! The tangent-space criterion for smoothness over a field. See Milne,
*Algebraic Groups*, Appendix A.71. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.ClassicalCriteria.ClassicalSmoothness

/-- The all-source-point tangent criterion in dual-number notation.
The affine source and target are smooth over the algebraically closed field;
these hypotheses imply finite type. Each tangent fibre is tested over K and
DualNumber K. The conclusion concerns the given morphism. -/
def TangentSmoothnessCriterion (K : Type u) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (X Y : Over (NaiveOrthogonal.Base (A := K))),
    IsAffine X.left → IsAffine Y.left → Smooth X.hom → Smooth Y.hom →
    ∀ (f : X ⟶ Y),
      (∀ (x : AffineEtaleReduction.affine (A := K) K ⟶ X)
        (p : AffineEtaleReduction.affine (A := K) (DualNumber K) ⟶ Y),
        AffineEtaleReduction.affineMap (TrivSqZeroExt.fstHom K K K) ≫ p = x ≫ f →
        ∃ q : AffineEtaleReduction.affine (A := K) (DualNumber K) ⟶ X,
          AffineEtaleReduction.affineMap (TrivSqZeroExt.fstHom K K K) ≫ q = x ∧ q ≫ f = p) →
      Smooth f.left

end LocalDensityMass.ClassicalCriteria.ClassicalSmoothness
