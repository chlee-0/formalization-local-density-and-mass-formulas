import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateClosedEmbedding
import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme

/-! The represented closed immersion preserves the scheme group laws. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
local instance glTargetGroup : GrpObj (glObject (k := k) R) := NaiveOrthogonal.groupObject _

/-- Every algebra-test point of the scheme morphism has the same matrices. -/
theorem glMorphism_points (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ glMorphism (k := k) R) =
      matrixPoint (k := k) R T p := by
  have h : p ≫ glMorphism (k := k) R =
      NaiveOrthogonal.affinePoint 0 (NaiveOrthogonal.lift 0 (matrixPoint (k := k) R T p)) := by
    rw [← glCoordinates_natural]
    change p ≫ affineMap (glCoordinates (k := k) R) =
      affineMap ((coordinates R p).comp (glCoordinates (k := k) R))
    rw [affineMap_comp,affineMap_coordinates]
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) h).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0
      (NaiveOrthogonal.lift 0 (matrixPoint (k := k) R T p))).trans
      (NaiveOrthogonal.represented_lift 0 (matrixPoint (k := k) R T p)))

/-- The entire point-group law on arbitrary commutative receiving algebras. -/
theorem glMorphism_points_mul (T : Type u) [CommRing T] [Algebra k T]
    (p q : affine (A := k) T ⟶ affine (A := k) R) :
    (p*q) ≫ glMorphism (k := k) R = (p ≫ glMorphism (k := k) R) * (q ≫ glMorphism (k := k) R) := by
  apply (NaiveOrthogonal.affinePointsMulEquiv 0 T).injective
  exact (glMorphism_points (k := k) R T (p*q)).trans
    (((matrixRepresentation (k := k) R T).map_mul p q).trans
      ((congrArg₂ (fun x y => x*y)
        (glMorphism_points (k := k) R T p).symm
        (glMorphism_points (k := k) R T q).symm).trans
        ((NaiveOrthogonal.affinePointsMulEquiv 0 T).map_mul
          (p ≫ glMorphism (k := k) R) (q ≫ glMorphism (k := k) R)).symm))

/-- Both categorical multiplication projections are retained on the tensor Spec. -/
theorem glMorphism_mul :
    μ[affine (A := k) R] ≫ glMorphism (k := k) R =
      (glMorphism (k := k) R ⊗ₘ glMorphism (k := k) R) ≫ μ[glObject (k := k) R] := by
  have h := glMorphism_points_mul (k := k) R (R ⊗[k] R)
    (ComponentAffine.tensorComparison R ≫ fst _ _) (ComponentAffine.tensorComparison R ≫ snd _ _)
  have he : (ComponentAffine.tensorComparison R ≫ fst _ _) *
      (ComponentAffine.tensorComparison R ≫ snd _ _) =
      ComponentAffine.tensorComparison R ≫ μ[affine (A := k) R] := by
    rw [← MonObj.comp_mul,Hom.mul_def,lift_fst_snd,Category.id_comp]
  rw [he] at h
  have hh : ComponentAffine.tensorComparison R ≫ μ[affine (A := k) R] ≫ glMorphism (k := k) R =
      ComponentAffine.tensorComparison R ≫ (glMorphism (k := k) R ⊗ₘ glMorphism (k := k) R) ≫
        μ[glObject (k := k) R] := by
    rw [← Category.assoc,h,Hom.mul_def,← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  apply Over.OverMorphism.ext
  apply (cancel_epi (pullbackSpecIso k R R).inv).mp
  exact congrArg (fun f => f.left) hh

/-- Closed GL group-scheme immersion, with unit derived from multiplication. -/
theorem glMorphism_isMonHom : IsMonHom (glMorphism (k := k) R) :=
  IntegralCyclicScheme.isMonHom_of_multiplication _ (glMorphism_mul (k := k) R)

/-- The same represented morphism supplies group homs on every scheme test. -/
def glTestPoints (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ affine (A := k) R) →* (X ⟶ glObject (k := k) R) := by
  letI := glMorphism_isMonHom (k := k) R
  exact { toFun p := p ≫ glMorphism (k := k) R
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }

theorem glTestPoints_injective (X : Over (NaiveOrthogonal.Base (A := k))) :
    Function.Injective (glTestPoints (k := k) R X) := by
  letI := glMorphism_closed (k := k) R
  letI : Mono (glMorphism (k := k) R).left := inferInstance
  letI : Mono (glMorphism (k := k) R) := Over.mono_of_mono_left _
  intro p q hpq
  exact (cancel_mono (glMorphism (k := k) R)).mp hpq
end LocalDensityMass.AffineFiniteCoordinate
