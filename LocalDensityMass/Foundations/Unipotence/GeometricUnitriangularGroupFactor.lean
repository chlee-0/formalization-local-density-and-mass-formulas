import LocalDensityMass.Foundations.AffineGeometry.Coordinates.GeometricCoordinatePointHom
import LocalDensityMass.Foundations.Unipotence.UnitriangularScheme

/-! Whole categorical group laws of the same geometric coordinate factor,
reflected from universal tensor points, including zero/nonreduced tests. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
  (K : Type u) [Field K] [Algebra k K]
  {N : ℕ} (b : Basis (Fin N) K (K ⊗[k] carrier (k := k) R))
local instance geometricGroupSource : GrpObj (affine (A := K) (K ⊗[k] R)) :=
  LeftTensorGroup.groupObject (k := k) R K
local instance geometricGroupTarget : GrpObj (Unitriangular.glObject K N) := NaiveOrthogonal.groupObject 0

/-- The whole geometric GL morphism of the same old universal coordinates. -/
def geometricGLMorphism : affine (A := K) (K ⊗[k] R) ⟶ Unitriangular.glObject K N :=
  affineMap (NaiveOrthogonal.lift 0 (geometricGLPoint (k := k) R K b))

theorem geometricGLMorphism_points (T : Type u) [CommRing T] [Algebra K T]
    [Algebra k T] [IsScalarTower k K T]
    (p : affine (A := K) T ⟶ affine (A := K) (K ⊗[k] R)) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ geometricGLMorphism (k := k) R K b) =
      geometricMatrixHom (k := k) R K b T p := by
  have he : p ≫ geometricGLMorphism (k := k) R K b =
      NaiveOrthogonal.affinePoint 0 ((coordinates (K ⊗[k] R) p).comp
        (NaiveOrthogonal.lift 0 (geometricGLPoint (k := k) R K b))) := by
    change p ≫ affineMap _ = affineMap _
    rw [affineMap_comp,affineMap_coordinates]
  let φ := coordinates (K ⊗[k] R) p
  let x := geometricGLPoint (k := k) R K b
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) he).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 (φ.comp (NaiveOrthogonal.lift 0 x))).trans
      ((NaiveOrthogonal.represented_natural 0 φ (NaiveOrthogonal.lift 0 x)).trans
        ((congrArg (fun q => q.map 0 φ) (NaiveOrthogonal.represented_lift 0 x)).trans
          (geometricMatrixHom_coordinates (k := k) R K b T p).symm)))

theorem geometricGLMorphism_points_mul (T : Type u) [CommRing T] [Algebra K T]
    [Algebra k T] [IsScalarTower k K T]
    (p q : affine (A := K) T ⟶ affine (A := K) (K ⊗[k] R)) :
    (p*q) ≫ geometricGLMorphism (k := k) R K b =
      (p ≫ geometricGLMorphism (k := k) R K b)*(q ≫ geometricGLMorphism (k := k) R K b) := by
  apply (NaiveOrthogonal.affinePointsMulEquiv 0 T).injective
  exact (geometricGLMorphism_points (k := k) R K b T (p*q)).trans
    (((geometricMatrixHom (k := k) R K b T).map_mul p q).trans
      ((congrArg₂ (fun x y => x*y)
        (geometricGLMorphism_points (k := k) R K b T p).symm
        (geometricGLMorphism_points (k := k) R K b T q).symm).trans
        ((NaiveOrthogonal.affinePointsMulEquiv 0 T).map_mul
          (p ≫ geometricGLMorphism (k := k) R K b)
          (q ≫ geometricGLMorphism (k := k) R K b)).symm))

/-- Both full universal tensor projections prove categorical multiplication. -/
theorem geometricGLMorphism_mul :
    μ[affine (A := K) (K ⊗[k] R)] ≫ geometricGLMorphism (k := k) R K b =
      (geometricGLMorphism (k := k) R K b ⊗ₘ geometricGLMorphism (k := k) R K b) ≫
        μ[Unitriangular.glObject K N] := by
  let B := K ⊗[k] R
  have h := geometricGLMorphism_points_mul (k := k) R K b (B ⊗[K] B)
    (ComponentAffine.tensorComparison B ≫ fst _ _) (ComponentAffine.tensorComparison B ≫ snd _ _)
  have he : (ComponentAffine.tensorComparison B ≫ fst (affine (A := K) B) _) *
      (ComponentAffine.tensorComparison B ≫ snd (affine (A := K) B) _) =
        ComponentAffine.tensorComparison B ≫ μ[affine (A := K) B] := by
    rw [← MonObj.comp_mul,Hom.mul_def,lift_fst_snd,Category.id_comp]
  rw [he] at h
  have hh : ComponentAffine.tensorComparison B ≫ μ[affine (A := K) B] ≫ geometricGLMorphism (k := k) R K b =
      ComponentAffine.tensorComparison B ≫ (geometricGLMorphism (k := k) R K b ⊗ₘ
        geometricGLMorphism (k := k) R K b) ≫ μ[Unitriangular.glObject K N] := by
    rw [← Category.assoc,h,Hom.mul_def,← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  apply Over.OverMorphism.ext
  apply (cancel_epi (pullbackSpecIso K B B).inv).mp
  exact congrArg (fun f => f.left) hh

theorem geometricGLMorphism_isMonHom : IsMonHom (geometricGLMorphism (k := k) R K b) :=
  IntegralCyclicScheme.isMonHom_of_multiplication _ (geometricGLMorphism_mul (k := k) R K b)

variable (h : Unitriangular.entries (geometricGLPoint (k := k) R K b).matrix ∧
  Unitriangular.entries (geometricGLPoint (k := k) R K b).inverse)
local instance unitriangularGroupTarget : GrpObj (Unitriangular.object K N) := Unitriangular.groupObject K N

/-- The same closed factor preserves multiplication and unit. -/
theorem unitriangularMorphism_isMonHom : IsMonHom (unitriangularMorphism (k := k) R K b h) := by
  let f := unitriangularMorphism (k := k) R K b h
  let i := Unitriangular.inclusion K N
  letI := Unitriangular.inclusion_isMonHom K N
  letI := Unitriangular.inclusion_closed K N
  letI : Mono i.left := inferInstance
  letI : Mono i := Over.mono_of_mono_left _
  have hf : IsMonHom (f ≫ i) := by
    rw [unitriangularMorphism_factor]
    exact geometricGLMorphism_isMonHom (k := k) R K b
  letI := hf
  apply IntegralCyclicScheme.isMonHom_of_multiplication f
  apply (cancel_mono i).mp
  simp only [Category.assoc,IsMonHom.mul_hom,← tensorHom_comp_tensorHom]
end LocalDensityMass.AffineFiniteCoordinate
