import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveProductCoordinates
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemes

/-! A Ga factor in the categorical Ga product. All other
coordinates are the group unit, including on nonreduced test schemes. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.FiniteAdditiveProductFactor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] {n : ℕ}
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownProduct : GrpObj (FiniteAdditiveProductCoordinates.object k n) :=
  ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors k n)

/-- The chosen coordinate is the identity. Every other coordinate is the unit. -/
def coordinates (j i : Fin n) : AdditiveGroupScheme.object k ⟶ AdditiveGroupScheme.object k :=
  if i = j then 𝟙 _ else 1

def inclusion (j : Fin n) : AdditiveGroupScheme.object k ⟶
    FiniteAdditiveProductCoordinates.object k n := Pi.lift (coordinates k j)

theorem projection (j i : Fin n) :
    inclusion k j ≫ Pi.π (FiniteAdditiveProductCoordinates.factors k n) i = coordinates k j i :=
  Pi.lift_comp_π _ _

theorem retraction (j : Fin n) :
    inclusion k j ≫ Pi.π (FiniteAdditiveProductCoordinates.factors k n) j = 𝟙 _ := by
  rw [projection,coordinates,if_pos rfl]

theorem coordinates_isMonHom (j i : Fin n) : IsMonHom (coordinates k j i) := by
  unfold coordinates
  split
  · infer_instance
  · apply ProductGroup.isMonHom_of_points
    · intro X
      exact MonObj.comp_one _
    · intro X p q
      simp only [MonObj.comp_one,mul_one]

theorem inclusion_isMonHom (j : Fin n) : IsMonHom (inclusion k j) := by
  letI (i : Fin n) : IsMonHom (coordinates k j i) := coordinates_isMonHom k j i
  exact ProductGroup.lift_isMonHom _ _

/-- Closedness follows from the retraction and separatedness of the
affine product, not a pointwise embedding certificate. -/
theorem inclusion_closed (j : Fin n) : IsClosedImmersion (inclusion k j).left := by
  letI : IsAffine (FiniteAdditiveProductCoordinates.polynomial k n).left :=
    inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (FiniteAdditiveProductCoordinates.object k n).left :=
    IsAffine.of_isIso (FiniteAdditiveProductCoordinates.iso k n).hom.left
  let p := Pi.π (FiniteAdditiveProductCoordinates.factors k n) j
  have hs : (inclusion k j).left ≫ p.left = 𝟙 _ :=
    congrArg (fun f => f.left) (retraction k j)
  letI : IsClosedImmersion ((inclusion k j).left ≫ p.left) := by
    rw [hs]
    infer_instance
  exact IsClosedImmersion.of_comp (inclusion k j).left p.left

/-- A zero-fold categorical product has only one map from every test. -/
theorem empty_hom_ext {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ FiniteAdditiveProductCoordinates.object k 0) : p = q := by
  apply Pi.hom_ext
  intro i
  exact Fin.elim0 i

end LocalDensityMass.FiniteAdditiveProductFactor
