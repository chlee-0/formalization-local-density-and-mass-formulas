import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveProductCoordinates
import LocalDensityMass.Foundations.Representations.CharacterSeriesTermination
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemes

/-! The finite character map and its entire polynomial
coordinates. Mono is derived from all-scheme separation, not point detection. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.FiniteCharacterProduct
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownProduct (n : ℕ) : GrpObj (FiniteAdditiveProductCoordinates.object k n) :=
  ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors k n)
variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
open WholeCharacterIntersection

def map (cs : List (Character G)) : G ⟶ FiniteAdditiveProductCoordinates.object k cs.length :=
  Pi.lift fun i => (cs.get i).1

theorem map_isMonHom (cs : List (Character G)) : IsMonHom (map cs) := by
  letI : ∀ i : Fin cs.length, IsMonHom (cs.get i).1 := fun i => (cs.get i).2
  exact ProductGroup.lift_isMonHom _ _

theorem projection (cs : List (Character G)) (i : Fin cs.length) :
    map cs ≫ Pi.π (FiniteAdditiveProductCoordinates.factors k cs.length) i = (cs.get i).1 :=
  Pi.lift_comp_π _ _

theorem comp_eq_iff (cs : List (Character G)) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ G) : (p ≫ map cs = q ≫ map cs) ↔ ∀ χ ∈ cs, p ≫ χ.1 = q ≫ χ.1 := by
  rw [List.forall_mem_iff_get]
  constructor
  · intro h i
    have hv := congrArg (fun f => f ≫ Pi.π (FiniteAdditiveProductCoordinates.factors k cs.length) i) h
    simpa only [Category.assoc,projection] using hv
  · intro h
    apply Pi.hom_ext
    intro i
    simpa only [Category.assoc,projection] using h i

/-- Categorical mono,including empty support and infinitesimal tests. -/
theorem mono (cs : List (Character G))
    (ht : letI := (stage cs).group; (𝟙 (stage cs).object) = 1) : Mono (map cs) where
  right_cancellation := by
    intro X p q h
    exact (CharacterSeriesTermination.terminal_separates cs ht X p q).mp ((comp_eq_iff cs X p q).mp h)

def coordinates (cs : List (Character G)) :
    FiniteAdditiveProductCoordinates.Ring k cs.length →ₐ[k] NaiveOrthogonal.globalRing G :=
  MvPolynomial.aeval fun i => CharacterIntersectionIdeals.value (cs.get i).1

/-- Entire Gamma-Spec coordinate map of the same product map. -/
theorem coordinate_triangle (cs : List (Character G)) :
    NaiveOrthogonal.affineOverHomEquiv (FiniteAdditiveProductCoordinates.Ring k cs.length) G
      (map cs ≫ (FiniteAdditiveProductCoordinates.iso k cs.length).hom) = coordinates cs := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [← FiniteAdditiveProductCoordinates.projection_value]
  rw [Category.assoc,FiniteAdditiveProductCoordinates.iso_hom_projection,projection]
  simp only [coordinates,MvPolynomial.aeval_X]
end LocalDensityMass.FiniteCharacterProduct
