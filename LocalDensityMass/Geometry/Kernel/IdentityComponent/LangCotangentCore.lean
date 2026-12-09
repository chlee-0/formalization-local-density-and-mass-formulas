import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore
import LocalDensityMass.Geometry.Components.RationalDescent.FiniteFieldSchemeFrobeniusCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangFieldTestsCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentAffineFieldBaseChange

/-! Whole cotangent maps of twisted orbit morphisms. A factor with zero
point differential can be frozen at its point value. The remaining
inverse and translation have algebraic inverses from the group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.LangCotangent
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R]
variable {S : Type u} [CommRing S] [Algebra A S]

/-- Freeze an entire algebra map at its augmentation. -/
def constant (ε : S →ₐ[A] A) (g : R →ₐ[A] S) : R →ₐ[A] S :=
  (Algebra.ofId A S).comp (ε.comp g)

@[simp] theorem constant_evaluation (ε : S →ₐ[A] A) (g : R →ₐ[A] S) (r : R) :
    ε (constant R ε g r) = ε (g r) := by simp [constant]

@[simp] theorem constant_d (ε : S →ₐ[A] A) (g : R →ₐ[A] S) (r : R) :
    IdentityDifferential.d S ε (constant R ε g r) = 0 :=
  IdentityDifferential.d_algebraMap S ε _

/-- Full tensor evaluation is unchanged when one factor is frozen. -/
theorem freeze_evaluation (ε : S →ₐ[A] A) (f g : R →ₐ[A] S) (z : R ⊗[A] R) :
    ε (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) z) =
      ε (Algebra.TensorProduct.lift f (constant R ε g) (fun _ _ => Commute.all _ _) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s => simp

/-- Leibniz and the zero differential give equality on the entire tensor. -/
theorem freeze_d (ε : S →ₐ[A] A) (f g : R →ₐ[A] S)
    (hg : ∀ r, IdentityDifferential.d S ε (g r) = 0) (z : R ⊗[A] R) :
    IdentityDifferential.d S ε
        (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) z) =
      IdentityDifferential.d S ε
        (Algebra.TensorProduct.lift f (constant R ε g) (fun _ _ => Commute.all _ _) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, IdentityDifferential.d_add, hx, hy]
  | tmul r s =>
    simp only [Algebra.TensorProduct.lift_tmul, IdentityDifferential.d_mul,
      hg, constant_d, smul_zero, zero_add, constant_evaluation]

section Group
variable [GrpObj (affine (A := A) R)]

/-- The constant group point, on the whole source scheme. -/
def constantPoint (y : affine (A := A) A ⟶ affine (A := A) R) :
    affine (A := A) R ⟶ affine (A := A) R := affineMap (Algebra.ofId A R) ≫ y

omit [GrpObj (affine (A := A) R)] in
theorem comp_constantPoint (h : affine (A := A) R ⟶ affine (A := A) R)
    (y : affine (A := A) A ⟶ affine (A := A) R) :
    h ≫ constantPoint R y = constantPoint R y := by
  unfold constantPoint
  rw [← Category.assoc]
  congr 1
  rw [← affineMap_coordinates R h, ← affineMap_comp]
  congr 1
  ext

theorem constantPoint_mul (x y : affine (A := A) A ⟶ affine (A := A) R) :
    constantPoint R (x * y) = constantPoint R x * constantPoint R y :=
  MonObj.comp_mul _ _ _

/-- Inverse followed by right translation, with the literal opposite-order inverse. -/
def inverseTranslation (y : affine (A := A) A ⟶ affine (A := A) R) :
    affine (A := A) R ⟶ affine (A := A) R := (𝟙 _)⁻¹ * constantPoint R y

def inverseTranslationInverse (y : affine (A := A) A ⟶ affine (A := A) R) :
    affine (A := A) R ⟶ affine (A := A) R := constantPoint R y * (𝟙 _)⁻¹

theorem inverseTranslation_hom_inv (y : affine (A := A) A ⟶ affine (A := A) R) :
    inverseTranslation R y ≫ inverseTranslationInverse R y = 𝟙 _ := by
  simp only [inverseTranslationInverse, MonObj.comp_mul, comp_constantPoint,
    GrpObj.comp_inv, Category.comp_id, inverseTranslation, mul_inv_rev, inv_inv]
  simp only [← mul_assoc, mul_inv_cancel, one_mul]

theorem inverseTranslation_inv_hom (y : affine (A := A) A ⟶ affine (A := A) R) :
    inverseTranslationInverse R y ≫ inverseTranslation R y = 𝟙 _ := by
  simp only [inverseTranslation, MonObj.comp_mul, comp_constantPoint,
    GrpObj.comp_inv, Category.comp_id, inverseTranslationInverse, mul_inv_rev, inv_inv]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- Coordinates give the algebra inverse, not a differential certificate. -/
def inverseTranslationEquiv (y : affine (A := A) A ⟶ affine (A := A) R) : R ≃ₐ[A] R :=
  AlgEquiv.ofAlgHom (coordinates R (inverseTranslation R y))
    (coordinates R (inverseTranslationInverse R y))
    (by rw [← coordinates_comp, affineMap_coordinates, inverseTranslation_hom_inv,
      coordinates_identity])
    (by rw [← coordinates_comp, affineMap_coordinates, inverseTranslation_inv_hom,
      coordinates_identity])

/-- The twisted orbit morphism; its parameter is a group point. -/
def orbit (F : R →ₐ[A] R) (x : affine (A := A) A ⟶ affine (A := A) R) :
    affine (A := A) R ⟶ affine (A := A) R :=
  (𝟙 _)⁻¹ * constantPoint R x * affineMap F

/-- Every scheme test evaluates the orbit with the ordered operations. -/
theorem orbit_points (F : R →ₐ[A] R) (x : affine (A := A) A ⟶ affine (A := A) R)
    (X : Over (NaiveOrthogonal.Base (A := A))) (p : X ⟶ affine (A := A) R) :
    p ≫ orbit R F x = p⁻¹ * (p ≫ constantPoint R x) * (p ≫ affineMap F) := by
  simp only [orbit, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id]

theorem orbit_coordinates (F : R →ₐ[A] R)
    (x : affine (A := A) A ⟶ affine (A := A) R) :
    coordinates R (orbit R F x) =
      (Algebra.TensorProduct.lift (coordinates R ((𝟙 (affine (A := A) R))⁻¹ * constantPoint R x))
        F (fun _ _ => Commute.all _ _)).comp (comultiplication (A := A) R) := by
  rw [orbit, coordinates_mul, coordinates_affineMap]

/-- Freezing uses the Frobenius value at the point, even when it is not fixed. -/
theorem orbit_frozen_coordinates (F : R →ₐ[A] R) (ε : R →ₐ[A] A)
    (x : affine (A := A) A ⟶ affine (A := A) R) :
    (Algebra.TensorProduct.lift (coordinates R ((𝟙 (affine (A := A) R))⁻¹ * constantPoint R x))
      (constant R ε F) (fun _ _ => Commute.all _ _)).comp (comultiplication (A := A) R) =
        (inverseTranslationEquiv R (x * affineMap (ε.comp F))).toAlgHom := by
  change _ = coordinates R (inverseTranslation R _)
  rw [inverseTranslation, constantPoint_mul, ← mul_assoc]
  have hc : coordinates R (constantPoint R (affineMap (ε.comp F))) = constant R ε F := by
    rw [constantPoint, coordinates_comp, coordinates_affineMap]
    rfl
  rw [coordinates_mul R ((𝟙 (affine (A := A) R))⁻¹ * constantPoint R x)
    (constantPoint R (affineMap (ε.comp F))), hc]

/-- Entire target augmentations agree with the frozen isomorphism. -/
theorem orbit_evaluation (F : R →ₐ[A] R) (ε : R →ₐ[A] A)
    (x : affine (A := A) A ⟶ affine (A := A) R) :
    ε.comp (inverseTranslationEquiv R (x * affineMap (ε.comp F))).toAlgHom =
      ε.comp (coordinates R (orbit R F x)) := by
  ext r
  rw [AlgHom.comp_apply, AlgHom.comp_apply, orbit_coordinates, ← orbit_frozen_coordinates R F ε x]
  exact (freeze_evaluation R ε _ F _).symm

/-- The whole orbit cotangent map equals inverse/right translation. -/
theorem orbit_pointDifferential (F : R →ₐ[A] R) (ε : R →ₐ[A] A)
    (x : affine (A := A) A ⟶ affine (A := A) R)
    (hF : ∀ r, IdentityDifferential.d R ε (F r) = 0) :
    IdentityDifferential.map R (ε.comp (coordinates R (orbit R F x))) ε
      (coordinates R (orbit R F x)) rfl =
        (IdentityDifferential.augmentedEquiv R (ε.comp (coordinates R (orbit R F x))) ε
          (inverseTranslationEquiv R (x * affineMap (ε.comp F)))
          (orbit_evaluation R F ε x)).toLinearMap := by
  apply IdentityDifferential.linearMap_ext
  intro r
  rw [IdentityDifferential.map_d, LinearEquiv.coe_toLinearMap,
    IdentityDifferential.augmentedEquiv_d, orbit_coordinates]
  change _ =
    IdentityDifferential.d R ε ((inverseTranslationEquiv R (x * affineMap (ε.comp F))).toAlgHom r)
  rw [← orbit_frozen_coordinates R F ε x]
  exact freeze_d R ε _ F hF _

/-- Zero Frobenius differential derives bijectivity, with no smoothness or Lang premise. -/
theorem orbit_pointDifferential_bijective (F : R →ₐ[A] R) (ε : R →ₐ[A] A)
    (x : affine (A := A) A ⟶ affine (A := A) R)
    (hF : ∀ r, IdentityDifferential.d R ε (F r) = 0) :
    Function.Bijective (IdentityDifferential.map R
      (ε.comp (coordinates R (orbit R F x))) ε (coordinates R (orbit R F x)) rfl) := by
  rw [orbit_pointDifferential R F ε x hF]
  exact (IdentityDifferential.augmentedEquiv R (ε.comp (coordinates R (orbit R F x))) ε
    (inverseTranslationEquiv R (x * affineMap (ε.comp F))) (orbit_evaluation R F ε x)).bijective
end Group
end LocalDensityMass.LangCotangent

namespace LocalDensityMass.ScalarLang
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] [Fintype k]
variable (R : Type u) [CommRing R] [Algebra k R]
variable (E : Type u) [Field E] [Algebra k E]
variable [GrpObj (affine (A := k) R)]
local instance rightScalars : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance originalScalarGroup : GrpObj (affine (A := E) (R ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R E

/-- Frobenius group diagrams survive on the same scalar group. -/
theorem frobenius_isMonHom :
    IsMonHom (affineMap (FiniteFieldScheme.scalarCoordinateFrobenius k R E)) := by
  letI : IsMonHom (affineMap (FiniteFieldScheme.coordinateFrobenius k R)) :=
    FiniteFieldScheme.frobenius_isMonHom k R
  exact ComponentAffineField.coordinateMap_isMonHom E (FiniteFieldScheme.coordinateFrobenius k R)

/-- Orbit on the scalar pullback group, with the coefficient Frobenius. -/
def orbit (x : affine (A := E) E ⟶ affine (A := E) (R ⊗[k] E)) :=
  LangCotangent.orbit (R ⊗[k] E) (FiniteFieldScheme.scalarCoordinateFrobenius k R E) x

/-- The entire twisted-orbit differential is invertible at every scalar point. -/
theorem orbit_pointDifferential_bijective (ε : R ⊗[k] E →ₐ[E] E)
    (x : affine (A := E) E ⟶ affine (A := E) (R ⊗[k] E)) :
    Function.Bijective (IdentityDifferential.map (R ⊗[k] E)
      (ε.comp (coordinates (R ⊗[k] E) (orbit k R E x))) ε
        (coordinates (R ⊗[k] E) (orbit k R E x)) rfl) := by
  apply LangCotangent.orbit_pointDifferential_bijective
  intro z
  letI := ε.toAlgebra
  change (1 : E) ⊗ₜ[R ⊗[k] E]
    KaehlerDifferential.D E (R ⊗[k] E) (FiniteFieldScheme.scalarCoordinateFrobenius k R E z) = 0
  rw [FiniteFieldScheme.scalarFrobenius_kaehler, TensorProduct.tmul_zero]

/-- Geometric Lang scheme morphism of the same scalar pullback group. -/
def lang : affine (A := E) (R ⊗[k] E) ⟶ affine (A := E) (R ⊗[k] E) :=
  (𝟙 _)⁻¹ * affineMap (FiniteFieldScheme.scalarCoordinateFrobenius k R E)

theorem lang_eq_orbit_one : lang k R E = orbit k R E 1 := by
  simp only [orbit, LangCotangent.orbit, LangCotangent.constantPoint, MonObj.comp_one,
    mul_one, lang]

/-- Geometric Lang has invertible whole cotangent maps,  -/
theorem lang_pointDifferential_bijective (ε : R ⊗[k] E →ₐ[E] E) :
    Function.Bijective (IdentityDifferential.map (R ⊗[k] E)
      (ε.comp (coordinates (R ⊗[k] E) (lang k R E))) ε
        (coordinates (R ⊗[k] E) (lang k R E)) rfl) := by
  rw [lang_eq_orbit_one]
  exact orbit_pointDifferential_bijective k R E ε 1

/-- Every scalar tensor coefficient retains the q-power point value. -/
theorem frobenius_fieldTests (p : ComponentPointGroup.Points (affine (A := E) (R ⊗[k] E))) :
    KernelPoint.fieldTests E R (p ≫ affineMap (FiniteFieldScheme.scalarCoordinateFrobenius k R E)) =
      KernelPoint.fieldTests E R p ≫ FiniteFieldScheme.frobenius k R := by
  apply (coordinatesEquiv R).injective
  ext r
  change coordinates R (KernelPoint.fieldTests E R (p ≫ affineMap (FiniteFieldScheme.scalarCoordinateFrobenius k R E))) r =
    coordinates R (KernelPoint.fieldTests E R p ≫ FiniteFieldScheme.frobenius k R) r
  rw [KernelPoint.fieldTests_coordinates, FiniteFieldScheme.frobenius_coordinates,
    KernelPoint.fieldTests_coordinates]
  change ComponentAffine.fieldPointCoordinates
    (p ≫ affineMap (FiniteFieldScheme.scalarCoordinateFrobenius k R E)) (r ⊗ₜ[k] (1 : E)) = _
  rw [ComponentAffine.fieldPointCoordinates_postcompose, AlgHom.comp_apply,
    FiniteFieldScheme.scalarCoordinateFrobenius_tmul, RationalPointScalar.tensorPoint_tmul]
  simp only [one_mul]
  exact map_pow (RationalPointScalar.baseCoordinates p) r _

/-- The true geometric scheme Lang retains the entire base-field test Lang point. -/
theorem lang_fieldTests (p : ComponentPointGroup.Points (affine (A := E) (R ⊗[k] E))) :
    KernelPoint.fieldTests E R (p ≫ lang k R E) =
      KernelPoint.fieldTests E R p ≫ FiniteFieldScheme.lang k R := by
  simp only [lang, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    map_mul, map_inv]
  rw [frobenius_fieldTests, FiniteFieldScheme.lang_points]

/-- Every scalar-test Lang value uses the inverse/product, on arbitrary schemes. -/
theorem lang_points (X : Over (NaiveOrthogonal.Base (A := E)))
    (p : X ⟶ affine (A := E) (R ⊗[k] E)) :
    p ≫ lang k R E = p⁻¹ * (p ≫ affineMap (FiniteFieldScheme.scalarCoordinateFrobenius k R E)) := by
  simp only [lang, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id]
end LocalDensityMass.ScalarLang
