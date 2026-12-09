import LocalDensityMass.Foundations.Unipotence.UnitriangularCoordinates
import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme

/-! Represented upper-unitriangular group scheme, closed in GL,
with both inverse arrays on every scheme test. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module Opposite CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular
variable (A : Type u) [CommRing A] (n : ℕ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- The matrix subgroup on global sections of every scheme test. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := A)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Point A n (NaiveOrthogonal.globalRing X.unop))
  map f := GrpCat.ofHom (pointMap (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext i j <;>
      simp [pointMap,NaiveOrthogonal.Point.map,NaiveOrthogonal.globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext i j <;>
      simp [pointMap,NaiveOrthogonal.Point.map,NaiveOrthogonal.globalPullback] <;> rfl

/-- Affine representation, including nonaffine/nonreduced scheme tests. -/
def schemeRepresented : (pointPresheaf A n ⋙ forget GrpCat).RepresentableBy (object A n) where
  homEquiv {X} := (NaiveOrthogonal.affineOverHomEquiv (Ring A n) X).trans represented
  homEquiv_comp f g := by
    change represented (NaiveOrthogonal.affineOverHomEquiv (Ring A n) _ (f ≫ g)) = _
    rw [NaiveOrthogonal.affineOverHomEquiv_comp,represented_natural]
    rfl

/-- Group object derived from the all-scheme point groups. -/
def groupObject : GrpObj (object A n) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf A n) (schemeRepresented A n)

local instance schemeGroup : GrpObj (object A n) := groupObject A n
local instance glSchemeGroup : GrpObj (glObject A n) := NaiveOrthogonal.groupObject 0

/-- All scheme-test group points recover the literal matrix subgroup. -/
def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := A))) :
    (X ⟶ object A n) ≃* Point A n (NaiveOrthogonal.globalRing X) where
  toEquiv := (schemeRepresented A n).homEquiv
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf A n)
    (schemeRepresented A n)).hom.app (op X)).hom.map_mul

/-- The closed inclusion retains both arrays on every scheme test. -/
theorem inclusion_points (X : Over (NaiveOrthogonal.Base (A := A))) (p : X ⟶ object A n) :
    NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ inclusion A n) =
      (schemePointsMulEquiv A n X p).val := by
  change NaiveOrthogonal.represented 0
    (NaiveOrthogonal.affineOverHomEquiv (GLRing A n) X (p ≫ AffineEtaleReduction.affineMap (quotient A n))) =
    NaiveOrthogonal.represented 0 ((NaiveOrthogonal.affineOverHomEquiv (Ring A n) X p).comp (quotient A n))
  rw [ComponentAffine.coordinates_spec_comp]

/-- All scheme points preserve multiplication through the same inclusion. -/
theorem inclusion_points_mul (X : Over (NaiveOrthogonal.Base (A := A))) (p q : X ⟶ object A n) :
    (p*q) ≫ inclusion A n = (p ≫ inclusion A n)*(q ≫ inclusion A n) := by
  apply (NaiveOrthogonal.schemePointsMulEquiv 0 X).injective
  rw [map_mul,inclusion_points,inclusion_points,inclusion_points,map_mul]
  rfl

/-- Both categorical multiplication projections, on the whole schemes. -/
theorem inclusion_mul :
    μ[object A n] ≫ inclusion A n = (inclusion A n ⊗ₘ inclusion A n) ≫ μ[glObject A n] := by
  have h := inclusion_points_mul A n (object A n ⊗ object A n) (fst _ _) (snd _ _)
  rw [Hom.mul_def,lift_fst_snd,Category.id_comp] at h
  rw [h,Hom.mul_def]
  congr 1

/-- Closed upper-unitriangular group-scheme inclusion. -/
theorem inclusion_isMonHom : IsMonHom (inclusion A n) :=
  IntegralCyclicScheme.isMonHom_of_multiplication _ (inclusion_mul A n)

/-- All schemes have faithful subgroup inclusion maps; no test restrictions. -/
def testPoints (X : Over (NaiveOrthogonal.Base (A := A))) :
    (X ⟶ object A n) →* (X ⟶ glObject A n) := by
  letI := inclusion_isMonHom A n
  exact { toFun p := p ≫ inclusion A n
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }

theorem testPoints_injective (X : Over (NaiveOrthogonal.Base (A := A))) :
    Function.Injective (testPoints A n X) := by
  letI := inclusion_closed A n
  letI : Mono (inclusion A n).left := inferInstance
  letI : Mono (inclusion A n) := Over.mono_of_mono_left _
  intro p q hpq
  exact (cancel_mono (inclusion A n)).mp hpq
end LocalDensityMass.Unitriangular
