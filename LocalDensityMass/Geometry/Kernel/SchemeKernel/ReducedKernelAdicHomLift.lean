import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.RingTheory.AdicCompletion.RingHom

/-! Complete a compatible family of *homomorphisms* from the split cyclic
labels. The square-zero cyclic correction is used in the finite quotient
tower; in the limit every label is completed and the homomorphism laws
are detected on all quotients. No integral exact-order point lift is used. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory

namespace LocalDensityMass.Manuscript.Section05

universe u
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction

variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  {O : Type u} [CommRing O] [Algebra A O]

theorem reduced_kernelpoints_map_comp {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (f : O →ₐ[A] B) (g : B →ₐ[A] C)
    (p : affine (A := A) O ⟶ affine (A := A) R) :
    pointsMap R g (pointsMap R f p) = pointsMap R (g.comp f) p := by
  change affineMap g ≫ (affineMap f ≫ p) = affineMap (g.comp f) ≫ p
  rw [← Category.assoc, ← affineMap_comp]

variable (J : Ideal O) (l : ℕ) [NeZero l]

abbrev ReducedKernelQuotientHom (n : ℕ) :=
  Multiplicative (ZMod l) →* (affine (A := A) (O ⧸ J ^ n) ⟶ affine (A := A) R)

variable (χ : (n : ℕ) → ReducedKernelQuotientHom R J l n)
  (hc : ∀ a b : ℕ, ∀ h : a ≤ b, ∀ c,
    pointsMap R (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)) (χ b c) = χ a c)

variable [IsAdicComplete J O]

def reducedKernelcompletedLabelCoordinates (c : Multiplicative (ZMod l)) : R →ₐ[A] O :=
  IsAdicComplete.liftAlgHom J (fun n => coordinates R (χ n c)) (by
    intro a b hab
    have h := congrArg (coordinates R) (hc a b hab c)
    simpa only [pointsMap, MonoidHom.coe_mk, OneHom.coe_mk, coordinates_comp] using h)

theorem reduced_kernelcompleted_label_reduction (c : Multiplicative (ZMod l)) (n : ℕ) :
    pointsMap R (Ideal.Quotient.mkₐ A (J ^ n))
      (affineMap (reducedKernelcompletedLabelCoordinates R J l χ hc c)) = χ n c := by
  change affineMap (Ideal.Quotient.mkₐ A (J ^ n)) ≫ affineMap _ = _
  rw [← affineMap_comp, reducedKernelcompletedLabelCoordinates, IsAdicComplete.mkₐ_comp_liftAlgHom,
    affineMap_coordinates]
  all_goals
    intro m k hmk
    have h := congrArg (coordinates R) (hc m k hmk c)
    simpa only [pointsMap, MonoidHom.coe_mk, OneHom.coe_mk, coordinates_comp] using h

theorem reduced_kernelpoints_equal_of_reductions
    (p q : affine (A := A) O ⟶ affine (A := A) R)
    (h : ∀ n, pointsMap R (Ideal.Quotient.mkₐ A (J ^ n)) p =
      pointsMap R (Ideal.Quotient.mkₐ A (J ^ n)) q) : p = q := by
  apply (coordinatesEquiv R).injective
  change coordinates R p = coordinates R q
  apply IsAdicComplete.algHom_ext J
  intro n
  have hh := congrArg (coordinates R) (h n)
  simpa only [pointsMap, MonoidHom.coe_mk, OneHom.coe_mk, coordinates_comp] using hh

/-- The whole completed family is a homomorphism, before choosing a section
of the lifted scheme at any particular root. -/
def reducedKernelcompletedHom :
    Multiplicative (ZMod l) →* (affine (A := A) O ⟶ affine (A := A) R) where
  toFun c := affineMap (reducedKernelcompletedLabelCoordinates R J l χ hc c)
  map_one' := by
    apply reduced_kernelpoints_equal_of_reductions R J
    intro n
    rw [reduced_kernelcompleted_label_reduction, map_one, map_one]
  map_mul' c d := by
    apply reduced_kernelpoints_equal_of_reductions R J
    intro n
    rw [map_mul, reduced_kernelcompleted_label_reduction, reduced_kernelcompleted_label_reduction,
      reduced_kernelcompleted_label_reduction, map_mul]

theorem reduced_kernelcompleted_hom_reduction (n : ℕ) (c : Multiplicative (ZMod l)) :
    pointsMap R (Ideal.Quotient.mkₐ A (J ^ n))
      (reducedKernelcompletedHom R J l χ hc c) = χ n c :=
  reduced_kernelcompleted_label_reduction R J l χ hc c n

end LocalDensityMass.Manuscript.Section05
