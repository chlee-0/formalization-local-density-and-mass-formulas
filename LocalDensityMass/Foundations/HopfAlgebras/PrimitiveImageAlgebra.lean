import LocalDensityMass.Geometry.Smoothening.AffineHopfSubalgebraBasic
import LocalDensityMass.Geometry.Smoothening.AffineHopfRepresentation
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap
import Mathlib.RingTheory.Adjoin.Singleton
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! The one-coordinate image algebra of a primitive, without reducedness.
Its whole operations are constructed from the ambient group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (r : R)
  (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)

def algebra : Subalgebra k R := Algebra.adjoin k ({r} : Set R)
def generator : algebra (k := k) R r := ⟨r,Algebra.subset_adjoin (Set.mem_singleton r)⟩

include hr in
theorem inverse_mem {x : R} (hx : x ∈ algebra (k := k) R r) : coinverse (A := k) R x ∈ algebra (k := k) R r := by
  letI := AffineHopf.hopf (k := k) R
  have hs : coinverse (A := k) R r = -r := AffineHopf.primitive_coinverse R r
    ((AffineHopf.primitive_iff R r).mpr hr)
  have hle : algebra (k := k) R r ≤ (algebra (k := k) R r).comap (coinverse (A := k) R) := by
    apply Algebra.adjoin_le
    intro x hx
    have hxr : x = r := Set.mem_singleton_iff.mp hx
    subst x
    change coinverse (A := k) R r ∈ algebra (k := k) R r
    rw [hs]
    exact (algebra (k := k) R r).neg_mem (generator (k := k) R r).property
  exact hle hx

def inverse : algebra (k := k) R r →ₐ[k] algebra (k := k) R r :=
  ((coinverse (A := k) R).comp (algebra (k := k) R r).val).codRestrict _ (fun x => inverse_mem (k := k) R r hr x.property)

theorem inverse_coordinates : (algebra (k := k) R r).val.comp (inverse (k := k) R r hr) =
    (coinverse (A := k) R).comp (algebra (k := k) R r).val := rfl

include hr in
theorem delta_mem {x : R} (hx : x ∈ algebra (k := k) R r) :
    comultiplication (A := k) R x ∈
      (Algebra.TensorProduct.map (algebra (k := k) R r).val (algebra (k := k) R r).val).range := by
  let B := algebra (k := k) R r
  let i := Algebra.TensorProduct.map B.val B.val
  have hle : B ≤ i.range.comap (comultiplication (A := k) R) := by
    apply Algebra.adjoin_le
    intro x hx
    have hxr : x = r := Set.mem_singleton_iff.mp hx
    subst x
    refine ⟨1 ⊗ₜ[k] generator (k := k) R r + generator (k := k) R r ⊗ₜ[k] 1,?_⟩
    change i _ = comultiplication (A := k) R r
    rw [hr,map_add]
    rfl
  exact hle hx

def deltaValue (x : algebra (k := k) R r) : algebra (k := k) R r ⊗[k] algebra (k := k) R r := Classical.choose (delta_mem (k := k) R r hr x.property)
theorem deltaValue_spec (x : algebra (k := k) R r) :
    Algebra.TensorProduct.map (algebra (k := k) R r).val (algebra (k := k) R r).val (deltaValue (k := k) R r hr x) =
      comultiplication (A := k) R x.val := Classical.choose_spec (delta_mem (k := k) R r hr x.property)

def delta : algebra (k := k) R r →ₐ[k] algebra (k := k) R r ⊗[k] algebra (k := k) R r where
  toFun := deltaValue (k := k) R r hr
  map_zero' := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R r)
    rw [deltaValue_spec,map_zero];exact map_zero _
  map_one' := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R r)
    rw [deltaValue_spec,map_one];exact map_one _
  map_add' x y := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R r)
    rw [map_add,deltaValue_spec,deltaValue_spec,deltaValue_spec];exact map_add _ _ _
  map_mul' x y := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R r)
    rw [map_mul,deltaValue_spec,deltaValue_spec,deltaValue_spec];exact map_mul _ _ _
  commutes' a := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R r)
    rw [deltaValue_spec]
    exact (congrArg (comultiplication (A := k) R) ((algebra (k := k) R r).val.commutes a)).trans
      ((comultiplication (A := k) R).commutes a) |>.trans
        ((Algebra.TensorProduct.map (algebra (k := k) R r).val (algebra (k := k) R r).val).commutes a).symm

theorem delta_coordinates :
    (Algebra.TensorProduct.map (algebra (k := k) R r).val (algebra (k := k) R r).val).comp (delta (k := k) R r hr) =
      (comultiplication (A := k) R).comp (algebra (k := k) R r).val := AlgHom.ext (deltaValue_spec (k := k) R r hr)

def epsilon : algebra (k := k) R r →ₐ[k] k := (counit (A := k) R).comp (algebra (k := k) R r).val

theorem counit_left :
    (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := algebra (k := k) R r) (epsilon (k := k) R r))
      (AlgHom.id k (algebra (k := k) R r))).comp (delta (k := k) R r hr) = AlgHom.id k (algebra (k := k) R r) :=
  AffineHopfSubalgebra.counit_left _ _ _ (delta_coordinates (k := k) R r hr) rfl
theorem counit_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k (algebra (k := k) R r))
      (ComponentAlgebra.pointOne (T := algebra (k := k) R r) (epsilon (k := k) R r))).comp (delta (k := k) R r hr) =
        AlgHom.id k (algebra (k := k) R r) :=
  AffineHopfSubalgebra.counit_right _ _ _ (delta_coordinates (k := k) R r hr) rfl
theorem antipode_left :
    (Algebra.TensorProduct.productMap (inverse (k := k) R r hr) (AlgHom.id k (algebra (k := k) R r))).comp (delta (k := k) R r hr) =
      ComponentAlgebra.pointOne (T := algebra (k := k) R r) (epsilon (k := k) R r) :=
  AffineHopfSubalgebra.antipode_left _ _ _ _ (delta_coordinates (k := k) R r hr) rfl (inverse_coordinates (k := k) R r hr)
theorem antipode_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k (algebra (k := k) R r)) (inverse (k := k) R r hr)).comp (delta (k := k) R r hr) =
      ComponentAlgebra.pointOne (T := algebra (k := k) R r) (epsilon (k := k) R r) :=
  AffineHopfSubalgebra.antipode_right _ _ _ _ (delta_coordinates (k := k) R r hr) rfl (inverse_coordinates (k := k) R r hr)
theorem coassociativity :
    (Algebra.TensorProduct.map (delta (k := k) R r hr) (AlgHom.id k (algebra (k := k) R r))).comp (delta (k := k) R r hr) =
      (Algebra.TensorProduct.assoc k k k (algebra (k := k) R r) (algebra (k := k) R r) (algebra (k := k) R r)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k (algebra (k := k) R r)) (delta (k := k) R r hr)).comp (delta (k := k) R r hr)) :=
  AffineHopfSubalgebra.coassociativity _ _ (delta_coordinates (k := k) R r hr)

def group : GrpObj (affine (A := k) (algebra (k := k) R r)) :=
  AffineHopfRepresentation.group _ (delta (k := k) R r hr) (epsilon (k := k) R r) (inverse (k := k) R r hr)
    (counit_left (k := k) R r hr) (counit_right (k := k) R r hr) (antipode_left (k := k) R r hr) (coassociativity (k := k) R r hr)

include hr in
theorem group_unit :
    letI := group (k := k) R r hr
    (η[affine (A := k) (algebra (k := k) R r)]).left =
    Spec.map (CommRingCat.ofHom (epsilon (k := k) R r).toRingHom) := by
  letI := group (k := k) R r hr
  exact AffineHopfRepresentation.group_unit _ _ _ _ (counit_left (k := k) R r hr) (counit_right (k := k) R r hr)
    (antipode_left (k := k) R r hr) (coassociativity (k := k) R r hr)

include hr in
theorem group_multiplication_tensor :
    letI := group (k := k) R r hr
    ComponentAffine.tensorComparison (algebra (k := k) R r) ≫
    μ[affine (A := k) (algebra (k := k) R r)] = affineMap (delta (k := k) R r hr) := by
  letI := group (k := k) R r hr
  exact AffineHopfRepresentation.group_multiplication_tensor _ _ _ _ (counit_left (k := k) R r hr) (counit_right (k := k) R r hr)
    (antipode_left (k := k) R r hr) (coassociativity (k := k) R r hr)

def projection : affine (A := k) R ⟶ affine (A := k) (algebra (k := k) R r) := affineMap (algebra (k := k) R r).val

include hr in
theorem projection_isMonHom :
    letI := group (k := k) R r hr
    IsMonHom (projection (k := k) R r) := by
  letI := group (k := k) R r hr
  exact ComponentAffine.isMonHom_from_coordinates _ (epsilon (k := k) R r) (delta (k := k) R r hr)
    (group_unit (k := k) R r hr) (group_multiplication_tensor (k := k) R r hr) rfl (delta_coordinates (k := k) R r hr).symm

include hr in
theorem generator_comul :
    letI := group (k := k) R r hr
    comultiplication (A := k) (algebra (k := k) R r) (generator (k := k) R r) =
    1 ⊗ₜ[k] generator (k := k) R r + generator (k := k) R r ⊗ₜ[k] 1 := by
  letI := group (k := k) R r hr
  have hd : comultiplication (A := k) (algebra (k := k) R r) = delta (k := k) R r hr := by
    have he : affineMap (comultiplication (A := k) (algebra (k := k) R r)) = affineMap (delta (k := k) R r hr) :=
      (ComponentAffine.extracted_comultiplication (B := algebra (k := k) R r)).symm.trans
        (group_multiplication_tensor (k := k) R r hr)
    have hh := congrArg (coordinates (algebra (k := k) R r)) he
    rwa [coordinates_affineMap,coordinates_affineMap] at hh
  rw [hd]
  apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R r)
  rw [show Algebra.TensorProduct.map (algebra (k := k) R r).val (algebra (k := k) R r).val
    (delta (k := k) R r hr (generator (k := k) R r)) = comultiplication (A := k) R r from deltaValue_spec (k := k) R r hr _,hr,map_add]
  rfl

theorem polynomial_surjective : Function.Surjective (Polynomial.aeval (generator (k := k) R r) : Polynomial k →ₐ[k] algebra (k := k) R r) := by
  intro b
  obtain ⟨p,hp⟩ := Algebra.adjoin_eq_exists_aeval k r b
  refine ⟨p,?_⟩
  apply Subtype.val_injective
  change (algebra (k := k) R r).val (Polynomial.aeval (generator (k := k) R r) p) = _
  rw [← AlgHom.comp_apply]
  have he : (algebra (k := k) R r).val.comp (Polynomial.aeval (generator (k := k) R r)) = Polynomial.aeval r := by
    apply Polynomial.algHom_ext
    simp [generator]
  rw [he]
  exact hp

omit [GrpObj (affine (A := k) R)] in
theorem finite_of_integral (hi : IsIntegral k r) : Module.Finite k (algebra (k := k) R r) :=
  Algebra.finite_adjoin_simple_of_isIntegral hi
end LocalDensityMass.PrimitiveImageAlgebra
