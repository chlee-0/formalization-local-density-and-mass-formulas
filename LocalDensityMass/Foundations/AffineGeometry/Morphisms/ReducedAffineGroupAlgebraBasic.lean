import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedCoordinatesBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic
/-! The literal reduction of a genuine affine group over a finite field is a
subgroup scheme. Its universal reduced tensor square supplies multiplication;
ALL scheme and algebra tests are retained, including nonreduced test rings. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.ReducedAffineGroup
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
variable (R : Type u) [CommRing R] [Algebra k R]

abbrev Ring := R ⧸ nilradical R

def quotient : R →ₐ[k] Ring R := Ideal.Quotient.mkₐ k _

def ringReduced : IsReduced (Ring R) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
attribute [local instance] ringReduced

def tensorReduced : IsReduced (Ring R ⊗[k] Ring R) :=
  FiniteFieldReducedTensor.reduced k (Ring R) (Ring R)
attribute [local instance] tensorReduced

variable [GrpObj (affine (A := k) R)]

/-- Old counit descends through the entire nilradical. -/
def reducedCounit : Ring R →ₐ[k] k := ReducedCoordinates.factor (counit (A := k) R)

omit [Fintype k] in
theorem reducedCounit_comp : (reducedCounit (k := k) R).comp (quotient (k := k) R) = counit (A := k) R :=
  ReducedCoordinates.factor_comp _

/-- Whole old inverse descends into the reduced coordinate ring. -/
def reducedCoinverse : Ring R →ₐ[k] Ring R :=
  ReducedCoordinates.factor ((quotient (k := k) R).comp (coinverse (A := k) R))

omit [Fintype k] in
theorem reducedCoinverse_comp :
    (reducedCoinverse (k := k) R).comp (quotient (k := k) R) = (quotient (k := k) R).comp (coinverse (A := k) R) :=
  ReducedCoordinates.factor_comp _

/-- Tensor reducedness kills every nilpotent product coefficient. -/
def reducedComultiplication : Ring R →ₐ[k] Ring R ⊗[k] Ring R :=
  ReducedCoordinates.factor ((Algebra.TensorProduct.map (quotient (k := k) R) (quotient (k := k) R)).comp
    (comultiplication (A := k) R))

theorem reducedComultiplication_comp :
    (reducedComultiplication (k := k) R).comp (quotient (k := k) R) =
      (Algebra.TensorProduct.map (quotient (k := k) R) (quotient (k := k) R)).comp (comultiplication (A := k) R) :=
  ReducedCoordinates.factor_comp _

variable {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]

/-- Literal full point associated to every reduced coordinate test. -/
def pointOfCoordinates (f : Ring R →ₐ[k] T) : affine (A := k) T ⟶ affine (A := k) R :=
  affineMap (f.comp (quotient (k := k) R))

omit [Fintype k] in
theorem pointOfCoordinates_natural (φ : T →ₐ[k] U) (f : Ring R →ₐ[k] T) :
    AffineEtaleReduction.pointsMap (A := k) R φ (pointOfCoordinates (k := k) R f) = pointOfCoordinates (k := k) R (φ.comp f) := by
  change affineMap φ ≫ affineMap _ = _
  rw [← affineMap_comp]
  rfl

/-- The whole nilradical equations on a full point, with no receiving restrictions. -/
def Condition (x : affine (A := k) T ⟶ affine (A := k) R) :=
  ∀ r ∈ nilradical R, coordinates R x r = 0

omit [Fintype k] [GrpObj (affine (A := k) R)] in
theorem pointOfCoordinates_condition (f : Ring R →ₐ[k] T) : Condition (k := k) R (pointOfCoordinates (k := k) R f) := by
  intro r hr
  rw [pointOfCoordinates, coordinates_affineMap]
  change f (Ideal.Quotient.mk _ r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

def coordinatesEquiv : (Ring R →ₐ[k] T) ≃
    {x : affine (A := k) T ⟶ affine (A := k) R // Condition (k := k) R x} where
  toFun f := ⟨pointOfCoordinates (k := k) R f, pointOfCoordinates_condition (k := k) R f⟩
  invFun x := Ideal.Quotient.liftₐ _ (coordinates R x.val) x.property
  left_inv f := by
    ext z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change coordinates R (pointOfCoordinates (k := k) R f) r = f (Ideal.Quotient.mk _ r)
    rw [pointOfCoordinates, coordinates_affineMap]
    rfl
  right_inv x := by
    apply Subtype.ext
    apply (AffineEtaleReduction.coordinatesEquiv R).injective
    change coordinates R _ = coordinates R _
    simp only [pointOfCoordinates, coordinates_affineMap]
    ext r
    rfl

omit [Fintype k] in
/-- True unit coordinates over every receiving algebra. -/
theorem pointOfCoordinates_one :
    pointOfCoordinates (k := k) R ((Algebra.ofId k T).comp (reducedCounit (k := k) R)) = 1 := by
  apply (AffineEtaleReduction.coordinatesEquiv R).injective
  change coordinates R _ = coordinates R _
  rw [pointOfCoordinates, coordinates_affineMap, coordinates_one, AlgHom.comp_assoc, reducedCounit_comp]

omit [Fintype k] in
/-- True inverse coordinates over every receiving algebra. -/
theorem pointOfCoordinates_inv (f : Ring R →ₐ[k] T) :
    pointOfCoordinates (k := k) R (f.comp (reducedCoinverse (k := k) R)) = (pointOfCoordinates (k := k) R f)⁻¹ := by
  apply (AffineEtaleReduction.coordinatesEquiv R).injective
  change coordinates R _ = coordinates R _
  simp only [pointOfCoordinates, coordinates_affineMap, coordinates_inv]
  rw [AlgHom.comp_assoc, reducedCoinverse_comp, AlgHom.comp_assoc]

/-- True product coordinates over every receiving algebra. Reducedness was
used only on the universal tensor square, never on T. -/
theorem pointOfCoordinates_mul (f g : Ring R →ₐ[k] T) :
    pointOfCoordinates (k := k) R ((Algebra.TensorProduct.productMap f g).comp (reducedComultiplication (k := k) R)) =
      pointOfCoordinates (k := k) R f * pointOfCoordinates (k := k) R g := by
  apply (AffineEtaleReduction.coordinatesEquiv R).injective
  change coordinates R _ = coordinates R _
  simp only [pointOfCoordinates, coordinates_affineMap, coordinates_mul]
  change ((Algebra.TensorProduct.productMap f g).comp (reducedComultiplication (k := k) R)).comp
    (quotient (k := k) R) = (Algebra.TensorProduct.productMap
      (f.comp (quotient (k := k) R)) (g.comp (quotient (k := k) R))).comp (comultiplication R)
  rw [AlgHom.comp_assoc, reducedComultiplication_comp,
    ComponentAffine.productMap_map, AlgHom.comp_assoc]

/-- The same nilradical quotient equations define a subgroup for all tests. -/
def points : Subgroup (affine (A := k) T ⟶ affine (A := k) R) where
  carrier := {x | Condition (k := k) R x}
  one_mem' := by
    rw [← pointOfCoordinates_one (k := k) R (T := T)]
    exact pointOfCoordinates_condition (k := k) R _
  mul_mem' := by
    intro x y hx hy
    let f := (coordinatesEquiv (k := k) R).symm ⟨x,hx⟩
    let g := (coordinatesEquiv (k := k) R).symm ⟨y,hy⟩
    have hf : pointOfCoordinates (k := k) R f = x := congrArg Subtype.val ((coordinatesEquiv (k := k) R).apply_symm_apply ⟨x,hx⟩)
    have hg : pointOfCoordinates (k := k) R g = y := congrArg Subtype.val ((coordinatesEquiv (k := k) R).apply_symm_apply ⟨y,hy⟩)
    rw [← hf, ← hg, ← pointOfCoordinates_mul]
    exact pointOfCoordinates_condition (k := k) R _
  inv_mem' := by
    intro x hx
    let f := (coordinatesEquiv (k := k) R).symm ⟨x,hx⟩
    have hf : pointOfCoordinates (k := k) R f = x := congrArg Subtype.val ((coordinatesEquiv (k := k) R).apply_symm_apply ⟨x,hx⟩)
    rw [← hf, ← pointOfCoordinates_inv]
    exact pointOfCoordinates_condition (k := k) R _

def algebraPointsEquiv : (Ring R →ₐ[k] T) ≃ points (k := k) R (T := T) := coordinatesEquiv (k := k) R

theorem points_map (φ : T →ₐ[k] U) {x : affine (A := k) T ⟶ affine (A := k) R}
    (hx : x ∈ points (k := k) R) : AffineEtaleReduction.pointsMap (A := k) R φ x ∈ points (k := k) R := by
  intro r hr
  rw [show coordinates R (AffineEtaleReduction.pointsMap (A := k) R φ x) = φ.comp (coordinates R x) from coordinates_comp R φ x,
    AlgHom.comp_apply, hx r hr, map_zero]

def pointsMap (φ : T →ₐ[k] U) : points (k := k) R (T := T) →* points (k := k) R (T := U) where
  toFun x := ⟨AffineEtaleReduction.pointsMap R φ x.val, points_map (k := k) R φ x.property⟩
  map_one' := Subtype.ext ((AffineEtaleReduction.pointsMap R φ).map_one)
  map_mul' x y := Subtype.ext ((AffineEtaleReduction.pointsMap R φ).map_mul x.val y.val)


omit [Fintype k] [GrpObj (affine (A := k) R)] in
/-- Faithful full-point coordinates on every test algebra. -/
theorem pointOfCoordinates_injective : Function.Injective (pointOfCoordinates (k := k) R (T := T)) := by
  intro f g h
  apply (coordinatesEquiv (k := k) R).injective
  exact Subtype.ext h

/-- Group on all reduced-target coordinate points; laws are reflected
through the full-point injection, not supplied as a certificate. -/
def algebraPointGroup : Group (Ring R →ₐ[k] T) where
  one := (Algebra.ofId k T).comp (reducedCounit (k := k) R)
  mul f g := (Algebra.TensorProduct.productMap f g).comp (reducedComultiplication (k := k) R)
  inv f := f.comp (reducedCoinverse (k := k) R)
  mul_assoc f g h := by
    change ComponentAlgebra.pointMul (reducedComultiplication (k := k) R)
      (ComponentAlgebra.pointMul (reducedComultiplication (k := k) R) f g) h =
      ComponentAlgebra.pointMul (reducedComultiplication (k := k) R) f
        (ComponentAlgebra.pointMul (reducedComultiplication (k := k) R) g h)
    simp only [ComponentAlgebra.pointMul]
    apply pointOfCoordinates_injective (k := k) R
    rw [pointOfCoordinates_mul, pointOfCoordinates_mul, pointOfCoordinates_mul,
      pointOfCoordinates_mul, mul_assoc]
  one_mul f := by
    change ComponentAlgebra.pointMul (reducedComultiplication (k := k) R)
      (ComponentAlgebra.pointOne (reducedCounit (k := k) R)) f = f
    simp only [ComponentAlgebra.pointMul, ComponentAlgebra.pointOne]
    apply pointOfCoordinates_injective (k := k) R
    rw [pointOfCoordinates_mul, pointOfCoordinates_one, one_mul]
  mul_one f := by
    change ComponentAlgebra.pointMul (reducedComultiplication (k := k) R) f
      (ComponentAlgebra.pointOne (reducedCounit (k := k) R)) = f
    simp only [ComponentAlgebra.pointMul, ComponentAlgebra.pointOne]
    apply pointOfCoordinates_injective (k := k) R
    rw [pointOfCoordinates_mul, pointOfCoordinates_one, mul_one]
  inv_mul_cancel f := by
    change ComponentAlgebra.pointMul (reducedComultiplication (k := k) R)
      (f.comp (reducedCoinverse (k := k) R)) f = ComponentAlgebra.pointOne (reducedCounit (k := k) R)
    simp only [ComponentAlgebra.pointMul, ComponentAlgebra.pointOne]
    apply pointOfCoordinates_injective (k := k) R
    rw [pointOfCoordinates_mul, pointOfCoordinates_inv, inv_mul_cancel, pointOfCoordinates_one]
attribute [local instance] algebraPointGroup

def algebraPointsMap (φ : T →ₐ[k] U) : (Ring R →ₐ[k] T) →* (Ring R →ₐ[k] U) where
  toFun f := φ.comp f
  map_one' := ComponentAlgebra.pointOne_postcompose (reducedCounit (k := k) R) φ
  map_mul' f g := ComponentAlgebra.pointMul_postcompose (reducedComultiplication (k := k) R) φ f g

abbrev object : Over (NaiveOrthogonal.Base (A := k)) := affine (A := k) (Ring R)

end LocalDensityMass.ReducedAffineGroup
