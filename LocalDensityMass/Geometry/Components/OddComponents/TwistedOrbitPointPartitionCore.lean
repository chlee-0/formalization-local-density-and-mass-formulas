import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsBasic
import LocalDensityMass.Foundations.GroupSchemes.OrbitInfinitesimalCore

/-! Right twisted orbit equivalence on group points. Its
classes are a Setoid quotient, not a group quotient or finite source action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineTwistedOrbit
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
variable (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
variable (F : R →ₐ[k] R)
abbrev Points := affine (A := k) k ⟶ affine (A := k) R

/-- Orbit morphism evaluates to the entire ordered right twisted action. -/
def act (x g : Points (k := k) R) : Points (k := k) R := g ≫ LangCotangent.orbit R F x

theorem act_eq (x g : Points (k := k) R) : act R F x g = g⁻¹ * x * (g ≫ affineMap F) := by
  rw [act, LangCotangent.orbit_points, OrbitInfinitesimal.point_constant]
  have hi : affineMap (Algebra.ofId k k) = 𝟙 (affine (A := k) k) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [hi, Category.id_comp]

variable [IsMonHom (affineMap F)]

theorem act_one (x : Points (k := k) R) : act R F x 1 = x := by
  rw [act_eq, MonObj.one_comp, inv_one, one_mul, mul_one]

/-- The same field point group gives a right action, with no ambient finite actor. -/
theorem act_mul (x g h : Points (k := k) R) : act R F x (g * h) = act R F (act R F x g) h := by
  simp only [act_eq, mul_inv_rev, MonObj.mul_comp, mul_assoc]

/-- True point orbit partition; multiplication of classes is not asserted. -/
def setoid : Setoid (Points (k := k) R) where
  r x y := ∃ g : Points (k := k) R, act R F x g = y
  iseqv := ⟨fun x => ⟨1, act_one R F x⟩, fun {x y} h => by
      obtain ⟨g, rfl⟩ := h
      refine ⟨g⁻¹, ?_⟩
      rw [← act_mul, mul_inv_cancel, act_one], fun {x y z} hxy hyz => by
      obtain ⟨g, rfl⟩ := hxy
      obtain ⟨h, rfl⟩ := hyz
      exact ⟨g * h, act_mul R F x g h⟩⟩

def pointClass (x : Points (k := k) R) : Quotient (setoid R F) := Quotient.mk _ x

theorem class_eq_iff (x y : Points (k := k) R) : pointClass R F x = pointClass R F y ↔
    ∃ g : Points (k := k) R, act R F x g = y := Quotient.eq

section Geometric
variable [IsAlgClosed k] [Algebra.FiniteType k R]

/-- Whole scheme image membership at a geometric point is exactly its orbit class. -/
theorem image_iff_class (x : Points (k := k) R) (ε : R →ₐ[k] k) :
    GeometricImagePoint.prime ε ∈ Set.range (LangCotangent.orbit R F x).left ↔
      pointClass R F x = pointClass R F (affineMap ε) := by
  rw [← affineMap_coordinates R (LangCotangent.orbit R F x)]
  change GeometricImagePoint.prime ε ∈ Set.range
    (PrimeSpectrum.comap (coordinates R (LangCotangent.orbit R F x)).toRingHom) ↔ _
  rw [GeometricImagePoint.image_iff_lift, class_eq_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨affineMap ψ, ?_⟩
    change affineMap ψ ≫ LangCotangent.orbit R F x = affineMap ε
    rw [← affineMap_coordinates R (LangCotangent.orbit R F x), ← affineMap_comp, hψ]
  · rintro ⟨g, hg⟩
    refine ⟨coordinates R g, ?_⟩
    change g ≫ LangCotangent.orbit R F x = affineMap ε at hg
    have h := congrArg (coordinates R) hg
    rw [← affineMap_coordinates R g, coordinates_comp, coordinates_affineMap] at h
    exact h
end Geometric
end LocalDensityMass.AffineTwistedOrbit
