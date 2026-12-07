import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineSchemeCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineGroupTest
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]

/-- Both full universal tensor projections reflect all-algebra products to
the categorical group law of the same displayed morphism. -/
theorem isMonHom_of_point_products (f : affine (A := k) R ⟶ E)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ∀ p q : affine (A := k) T ⟶ affine (A := k) R,
        (p*q) ≫ f = (p ≫ f)*(q ≫ f)) : IsMonHom f := by
  apply IntegralCyclicScheme.isMonHom_of_multiplication f
  have hh := h (R ⊗[k] R)
    (ComponentAffine.tensorComparison R ≫ fst _ _) (ComponentAffine.tensorComparison R ≫ snd _ _)
  have he : (ComponentAffine.tensorComparison R ≫ fst _ _) *
      (ComponentAffine.tensorComparison R ≫ snd _ _) =
      ComponentAffine.tensorComparison R ≫ μ[affine (A := k) R] := by
    rw [← MonObj.comp_mul,Hom.mul_def,lift_fst_snd,Category.id_comp]
  rw [he] at hh
  have hz : ComponentAffine.tensorComparison R ≫ μ[affine (A := k) R] ≫ f =
      ComponentAffine.tensorComparison R ≫ (f ⊗ₘ f) ≫ μ[E] := by
    rw [← Category.assoc,hh,Hom.mul_def,← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  apply Over.OverMorphism.ext
  apply (cancel_epi (pullbackSpecIso k R R).inv).mp
  exact congrArg (fun g => g.left) hz
end LocalDensityMass.AffineGroupTest
