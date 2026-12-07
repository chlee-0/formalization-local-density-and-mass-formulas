import LocalDensityMass.Foundations.CotangentTheory.IdentityDifferentialGenericFiber

/-! Translation coordinates of the given affine group and their maps on
point cotangent modules. All inverses come from the point-group laws. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
variable {T : Type u} [CommRing T] [Algebra A T]

/-- The scalar-extended evaluation at a group point. -/
def pointEvaluation (x : affine (A := A) T ⟶ affine (A := A) R) : T ⊗[A] R →ₐ[T] T :=
  Algebra.TensorProduct.lift (AlgHom.id T T) (coordinates R x)
    (fun _ _ => Commute.all _ _)

omit [GrpObj (affine (A := A) R)] in
@[simp] theorem pointEvaluation_tmul (x : affine (A := A) T ⟶ affine (A := A) R) (a : T) (r : R) :
    pointEvaluation R x (a ⊗ₜ[A] r) = a * coordinates R x r := rfl

/-- Pullback by left translation, fixing the target scalars literally. -/
def translation (x : affine (A := A) T ⟶ affine (A := A) R) : T ⊗[A] R →ₐ[T] T ⊗[A] R :=
  Algebra.TensorProduct.lift (Algebra.ofId T (T ⊗[A] R))
    (coordinates R (affineMap (Algebra.TensorProduct.includeLeft :
      T →ₐ[A] T ⊗[A] R) ≫ x *
      affineMap (Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R)))
    (fun _ _ => Commute.all _ _)

@[simp] theorem translation_tmul (x : affine (A := A) T ⟶ affine (A := A) R)
    (a : T) (r : R) :
    translation R x (a ⊗ₜ[A] r) = (a ⊗ₜ[A] (1 : R)) *
      coordinates R (affineMap (Algebra.TensorProduct.includeLeft :
        T →ₐ[A] T ⊗[A] R) ≫ x *
        affineMap (Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R)) r := rfl

@[simp] theorem translation_includeRight (x : affine (A := A) T ⟶ affine (A := A) R) :
    ((translation R x).restrictScalars A).comp Algebra.TensorProduct.includeRight =
      coordinates R (affineMap (Algebra.TensorProduct.includeLeft :
        T →ₐ[A] T ⊗[A] R) ≫ x *
        affineMap (Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R)) := by
  ext r
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, translation_tmul,
    ← Algebra.TensorProduct.one_def, one_mul]

/-- Evaluation of translation is the same multiplication of group points. -/
theorem translation_coordinates (x : affine (A := A) T ⟶ affine (A := A) R)
    {U : Type u} [CommRing U] [Algebra A U]
    (a : T →ₐ[A] U) (y : affine (A := A) U ⟶ affine (A := A) R) :
    ((Algebra.TensorProduct.lift a (coordinates R y) (fun _ _ => Commute.all _ _)).comp
      ((translation R x).restrictScalars A)).comp Algebra.TensorProduct.includeRight =
        coordinates R ((affineMap a ≫ x) * y) := by
  let q : T ⊗[A] R →ₐ[A] U :=
    Algebra.TensorProduct.lift a (coordinates R y) (fun _ _ => Commute.all _ _)
  have hleft : q.comp (Algebra.TensorProduct.includeLeft : T →ₐ[A] T ⊗[A] R) = a := by
    ext t
    simp [q]
  have hright : q.comp (Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R) =
      coordinates R y := by
    ext r
    simp [q]
  rw [AlgHom.comp_assoc, translation_includeRight]
  change q.comp (coordinates R (_ * _)) = _
  rw [← coordinates_comp]
  change coordinates R ((pointsMap R q) (_ * _)) = _
  rw [(pointsMap R q).map_mul]
  congr 1
  apply congrArg₂ (· * ·)
  · change affineMap q ≫ (affineMap _ ≫ x) = affineMap a ≫ x
    rw [← Category.assoc, ← affineMap_comp, hleft]
  · change affineMap q ≫ affineMap _ = y
    rw [← affineMap_comp, hright, affineMap_coordinates]

/-- Composition reverses the point multiplication, as Spec coordinates do. -/
theorem translation_comp (x y : affine (A := A) T ⟶ affine (A := A) R) :
    (translation R y).comp (translation R x) = translation R (x * y) := by
  apply Algebra.TensorProduct.ext
  · ext
  · let a : T →ₐ[A] T ⊗[A] R := Algebra.TensorProduct.includeLeft
    let z : affine (A := A) (T ⊗[A] R) ⟶ affine (A := A) R :=
      affineMap a ≫ y * affineMap (Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R)
    have h := translation_coordinates R x a z
    change (((translation R y).restrictScalars A).comp
      ((translation R x).restrictScalars A)).comp Algebra.TensorProduct.includeRight = _
    have hq : Algebra.TensorProduct.lift a (coordinates R z) (fun _ _ => Commute.all _ _) =
        (translation R y).restrictScalars A := by
      rfl
    rw [hq] at h
    rw [h]
    rw [translation_includeRight]
    change coordinates R (_ * (_ * _)) = coordinates R (_ * _)
    rw [← mul_assoc]
    change coordinates R ((pointsMap R a) x * (pointsMap R a) y * _) = _
    rw [← (pointsMap R a).map_mul]
    rfl

@[simp] theorem translation_one :
    translation R (1 : affine (A := A) T ⟶ affine (A := A) R) = AlgHom.id T (T ⊗[A] R) := by
  apply Algebra.TensorProduct.ext
  · ext
  · rw [translation_includeRight]
    ext r
    change coordinates R ((pointsMap R (Algebra.TensorProduct.includeLeft :
      T →ₐ[A] T ⊗[A] R)) 1 * _) r = _
    rw [(pointsMap R (Algebra.TensorProduct.includeLeft :
      T →ₐ[A] T ⊗[A] R)).map_one, one_mul, coordinates_affineMap]
    rfl

/-- Translation has its inverse-point translation as algebra inverse. -/
def translationEquiv (x : affine (A := A) T ⟶ affine (A := A) R) : T ⊗[A] R ≃ₐ[T] T ⊗[A] R :=
  AlgEquiv.ofAlgHom (translation R x) (translation R x⁻¹)
    (by rw [translation_comp, inv_mul_cancel, translation_one])
    (by rw [translation_comp, mul_inv_cancel, translation_one])

/-- Translation transports evaluation at x to the scalar-extended identity. -/
theorem pointEvaluation_translation (x : affine (A := A) T ⟶ affine (A := A) R) :
    (IdentityDifferential.tensorCounit R (counit R) T).comp (translation R x) =
      pointEvaluation R x := by
  apply Algebra.TensorProduct.ext
  · ext
  · have h := translation_coordinates R x (AlgHom.id A T) (1 : affine (A := A) T ⟶ affine (A := A) R)
    have hq : Algebra.TensorProduct.lift (AlgHom.id A T)
        (coordinates R (1 : affine (A := A) T ⟶ affine (A := A) R)) (fun _ _ => Commute.all _ _) =
        (IdentityDifferential.tensorCounit R (counit R) T).restrictScalars A := by
      apply Algebra.TensorProduct.ext
      · ext t
        simp [IdentityDifferential.tensorCounit]
      · ext r
        simp [coordinates_one, IdentityDifferential.tensorCounit]
    rw [hq] at h
    have hi : affineMap (AlgHom.id A T) = 𝟙 (affine (A := A) T) := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _
    rw [hi, Category.id_comp, mul_one] at h
    ext r
    have hr := DFunLike.congr_fun h r
    simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, pointEvaluation_tmul, one_mul] using hr

namespace IdentityDifferential
variable {B : Type u} [CommRing B]
variable (S : Type u) [CommRing S] [Algebra B S] (ε : S →ₐ[B] B)
variable {V : Type u} [CommRing V] [Algebra B V]

/-- An augmented algebra isomorphism gives both identity differential inverses. -/
def augmentedEquiv (εV : V →ₐ[B] B) (e : S ≃ₐ[B] V)
    (he : εV.comp e.toAlgHom = ε) : Module S ε ≃ₗ[B] Module V εV := by
  have hi : ε.comp e.symm.toAlgHom = εV := by
    ext v
    have h := DFunLike.congr_fun he (e.symm v)
    simpa using h.symm
  exact LinearEquiv.ofLinear (map S ε εV e.toAlgHom he)
    (map V εV ε e.symm.toAlgHom hi) (by
      apply linearMap_ext V εV
      intro v
      simp) (by
      apply linearMap_ext S ε
      intro s
      simp)

@[simp] theorem augmentedEquiv_d (εV : V →ₐ[B] B) (e : S ≃ₐ[B] V)
    (he : εV.comp e.toAlgHom = ε) (s : S) :
    augmentedEquiv S ε εV e he (d S ε s) = d V εV (e s) := map_d S ε εV e.toAlgHom he s

variable (T : Type u) [CommRing T] [Algebra A T]
variable (R : Type u) [CommRing R] [Algebra A R] (ε : R →ₐ[A] A)

/-- The literal counit derivation after scalar extension. -/
def fromTensorIdentity :
    Module (T ⊗[A] R) (tensorCounit R ε T) →ₗ[T] T ⊗[A] Module R ε :=
  lift (T ⊗[A] R) (tensorCounit R ε T) (tensorD R ε T)
    (by
      rw [Algebra.TensorProduct.one_def, tensorD_tmul]
      have hd : d R ε 1 = 0 := by
        simpa only [map_one] using d_algebraMap R ε 1
      exact (congrArg (fun z : Module R ε => (1 : T) ⊗ₜ[A] z) hd).trans
        (TensorProduct.tmul_zero (R := A) (Module R ε) (1 : T)))
    (tensorD_mul R ε T)

@[simp] theorem fromTensorIdentity_d (z : T ⊗[A] R) :
    fromTensorIdentity T R ε (d (T ⊗[A] R) (tensorCounit R ε T) z) =
      tensorD R ε T z := lift_d _ _ _ _ _ _

instance tensorIdentityModuleA :
    _root_.Module A (Module (T ⊗[A] R) (tensorCounit R ε T)) :=
  _root_.Module.compHom _ (algebraMap A T)

instance tensorIdentityScalarTower :
    IsScalarTower A T (Module (T ⊗[A] R) (tensorCounit R ε T)) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- Coordinate differentiation at the extended identity, with A scalars. -/
def tensorIdentityCoordinateD : R →ₗ[A] Module (T ⊗[A] R) (tensorCounit R ε T) :=
  ((dLinear (T ⊗[A] R) (tensorCounit R ε T)).restrictScalars A).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R).toLinearMap

theorem tensorIdentityCoordinateD_mul (r s : R) :
    tensorIdentityCoordinateD T R ε (r * s) =
      ε r • tensorIdentityCoordinateD T R ε s +
        ε s • tensorIdentityCoordinateD T R ε r := by
  change d (T ⊗[A] R) (tensorCounit R ε T)
    ((Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R) (r * s)) = _
  rw [map_mul, d_mul]
  change (1 * algebraMap A T (ε r)) • _ + (1 * algebraMap A T (ε s)) • _ = _
  rw [one_mul, one_mul, algebraMap_smul, algebraMap_smul]
  rfl

/-- The inverse constructed by universal identity derivations and literal base change. -/
def toTensorIdentity : T ⊗[A] Module R ε →ₗ[T]
    Module (T ⊗[A] R) (tensorCounit R ε T) :=
  (lift R ε (tensorIdentityCoordinateD T R ε)
    (by change d _ _ (1 : T ⊗[A] R) = 0; simp [d] <;> rfl)
    (tensorIdentityCoordinateD_mul T R ε)).liftBaseChange T

@[simp] theorem toTensorIdentity_tmul_d (a : T) (r : R) :
    toTensorIdentity T R ε (a ⊗ₜ[A] d R ε r) =
      a • d (T ⊗[A] R) (tensorCounit R ε T) ((1 : T) ⊗ₜ[A] r) := by
  rw [toTensorIdentity, LinearMap.liftBaseChange_tmul, lift_d]
  rfl

/-- Scalar extension of the identity module, proved on all coordinate relations. -/
def tensorIdentityEquiv : Module (T ⊗[A] R) (tensorCounit R ε T) ≃ₗ[T]
    T ⊗[A] Module R ε :=
  LinearEquiv.ofLinear (fromTensorIdentity T R ε) (toTensorIdentity T R ε) (by
    apply LinearMap.restrictScalars_injective A
    apply TensorProduct.ext'
    intro a v
    have hv : v ∈ Submodule.span A (Set.range (d R ε)) := by
      rw [span_range_d]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨r, rfl⟩ := hv
      change fromTensorIdentity T R ε (toTensorIdentity T R ε
        (a ⊗ₜ[A] d R ε r)) = a ⊗ₜ[A] d R ε r
      simp only [toTensorIdentity_tmul_d, map_smul,
        fromTensorIdentity_d, tensorD_tmul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | zero => simp
    | add v w _ _ hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
    | smul b v _ hv =>
      rw [TensorProduct.tmul_smul, map_smul, map_smul, hv]) (by
    apply linearMap_ext (T ⊗[A] R) (tensorCounit R ε T)
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      change toTensorIdentity T R ε (fromTensorIdentity T R ε
        (d (T ⊗[A] R) (tensorCounit R ε T) 0)) =
          d (T ⊗[A] R) (tensorCounit R ε T) 0
      have hd : d (T ⊗[A] R) (tensorCounit R ε T) 0 = 0 :=
        (dLinear (T ⊗[A] R) (tensorCounit R ε T)).map_zero
      exact (congrArg (fun z : Module (T ⊗[A] R) (tensorCounit R ε T) =>
        toTensorIdentity T R ε (fromTensorIdentity T R ε z)) hd).trans
        (((congrArg (toTensorIdentity T R ε) (fromTensorIdentity T R ε).map_zero).trans
          (toTensorIdentity T R ε).map_zero).trans hd.symm)
    | add z w hz hw => simp only [d_add, map_add, hz, hw]
    | tmul a r =>
      simp only [LinearMap.comp_apply, fromTensorIdentity_d, tensorD_tmul,
        toTensorIdentity_tmul_d, LinearMap.id_apply]
      have h := d_smul (T ⊗[A] R) (tensorCounit R ε T) a ((1 : T) ⊗ₜ[A] r)
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h.symm)

@[simp] theorem tensorIdentityEquiv_d (a : T) (r : R) :
    tensorIdentityEquiv T R ε
      (d (T ⊗[A] R) (tensorCounit R ε T) (a ⊗ₜ[A] r)) =
        a ⊗ₜ[A] d R ε r := fromTensorIdentity_d _ _ _ _

end IdentityDifferential

/-- Cotangents at every scalar-algebra point are transported to the identity. -/
def translationDifferentialEquiv (x : affine (A := A) T ⟶ affine (A := A) R) :
    IdentityDifferential.Module (T ⊗[A] R) (pointEvaluation R x) ≃ₗ[T]
      IdentityDifferential.Module (T ⊗[A] R)
        (IdentityDifferential.tensorCounit R (counit R) T) :=
  IdentityDifferential.augmentedEquiv (T ⊗[A] R) (pointEvaluation R x)
    (IdentityDifferential.tensorCounit R (counit R) T) (translationEquiv R x)
    (pointEvaluation_translation R x)

@[simp] theorem translationDifferentialEquiv_d
    (x : affine (A := A) T ⟶ affine (A := A) R) (z : T ⊗[A] R) :
    translationDifferentialEquiv R x
      (IdentityDifferential.d (T ⊗[A] R) (pointEvaluation R x) z) =
        IdentityDifferential.d (T ⊗[A] R)
          (IdentityDifferential.tensorCounit R (counit R) T) (translation R x z) :=
  IdentityDifferential.augmentedEquiv_d (T ⊗[A] R) (pointEvaluation R x)
    (IdentityDifferential.tensorCounit R (counit R) T) (translationEquiv R x)
    (pointEvaluation_translation R x) z

/-- All point cotangents are the scalar extension of the same identity module. -/
def pointIdentityEquiv (x : affine (A := A) T ⟶ affine (A := A) R) :
    IdentityDifferential.Module (T ⊗[A] R) (pointEvaluation R x) ≃ₗ[T]
      T ⊗[A] identityDifferential (A := A) R :=
  (translationDifferentialEquiv R x).trans
    (IdentityDifferential.tensorIdentityEquiv T R (counit R))

/-- The coordinate equation retains the translated coordinate. -/
@[simp] theorem pointIdentityEquiv_d (x : affine (A := A) T ⟶ affine (A := A) R)
    (z : T ⊗[A] R) :
    pointIdentityEquiv R x (IdentityDifferential.d (T ⊗[A] R) (pointEvaluation R x) z) =
      IdentityDifferential.tensorD R (counit R) T (translation R x z) := by
  change IdentityDifferential.fromTensorIdentity T R (counit R)
    (translationDifferentialEquiv R x (IdentityDifferential.d _ _ z)) = _
  rw [translationDifferentialEquiv_d, IdentityDifferential.fromTensorIdentity_d]

end LocalDensityMass.AffineEtaleReduction
