import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAlgebraPointGroup
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCoordinateOperations
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentMixedScalarRecovery
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

/-! Finite-function Hopf operations from the finite group law.
Whole tensor coordinates prove all group identities before scheme representation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFunctionGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k C D : Type u} [CommRing k] [Fintype C] [DecidableEq C]

/-- Uncurrying of function algebras over an arbitrary commutative ring. -/
def uncurryEquiv : (C → D → k) ≃ₐ[k] (C × D → k) where
  toFun f p := f p.1 p.2
  invFun f c d := f (c,d)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Complete mixed function tensor recovery over any commutative ring. -/
def mixedEquiv : (C → k) ⊗[k] (D → k) ≃ₐ[k] (C × D → k) :=
  (Algebra.TensorProduct.comm k (C → k) (D → k)).trans
    ((Algebra.TensorProduct.piScalarRight k k (D → k) C).trans uncurryEquiv)

theorem mixedEquiv_tmul (f : C → k) (g : D → k) (c : C) (d : D) :
    (mixedEquiv (k := k) (C := C) (D := D)) (f ⊗ₜ[k] g) (c,d) = f c * g d := by
  rfl

abbrev pairEquiv : (C → k) ⊗[k] (C → k) ≃ₐ[k] (C × C → k) := mixedEquiv

def tripleEquiv : ((C → k) ⊗[k] (C → k)) ⊗[k] (C → k) ≃ₐ[k] ((C × C) × C → k) :=
  (Algebra.TensorProduct.congr (pairEquiv (k := k) (C := C)) (AlgEquiv.refl : (C → k) ≃ₐ[k] (C → k))).trans
    mixedEquiv

theorem tripleEquiv_tmul (w : (C → k) ⊗[k] (C → k)) (f : C → k) (c d t : C) :
    (tripleEquiv (k := k) (C := C)) (w ⊗ₜ[k] f) ((c,d),t) = (pairEquiv (k := k) (C := C)) w (c,d) * f t := by
  change (mixedEquiv (k := k) (C := C × C) (D := C)) (Algebra.TensorProduct.congr (pairEquiv (k := k) (C := C))
    (AlgEquiv.refl : (C → k) ≃ₐ[k] (C → k)) (w ⊗ₜ[k] f)) ((c,d),t) = _
  change (mixedEquiv (k := k) (C := C × C) (D := C))
    (((pairEquiv (k := k) (C := C)) w) ⊗ₜ[k] f) ((c,d),t) = _
  exact mixedEquiv_tmul _ _ _ _

variable [Group C]
/-- Full multiplication coefficients of the group C. -/
def productCoefficients : (C → k) →ₐ[k] (C × C → k) where
  toFun f p := f (p.1 * p.2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Tensor-valued (comultiplication (k := k) (C := C)), using finite product recovery. -/
def comultiplication : (C → k) →ₐ[k] (C → k) ⊗[k] (C → k) :=
  (pairEquiv (k := k) (C := C)).symm.toAlgHom.comp productCoefficients

def counit : (C → k) →ₐ[k] k := Pi.evalAlgHom k (fun _ : C => k) 1

def antipode : (C → k) →ₐ[k] (C → k) where
  toFun f c := f c⁻¹
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem comultiplication_coefficient (f : C → k) (c d : C) :
    (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) f) (c,d) = f (c*d) := by
  change (pairEquiv (k := k) (C := C)) ((pairEquiv (k := k) (C := C)).symm (productCoefficients f)) (c,d) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem left_counit :
    (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := C → k) counit)
      (AlgHom.id k (C → k))).comp (comultiplication (k := k) (C := C)) = AlgHom.id k (C → k) := by
  apply AlgHom.ext
  intro f
  funext c
  change Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := C → k) (counit (k := k) (C := C))) (AlgHom.id k (C → k))
    ((comultiplication (k := k) (C := C)) f) c = f c
  calc
    _ = (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) f) (1,c) :=
      ComponentCoordinate.productMap_coordinate (AlgHom.id k (C → k)) (pairEquiv (k := k) (C := C)).toAlgHom
        (mixedEquiv_tmul) _ _ (fun _ => 1) id (fun _ _ => rfl) (fun _ _ => rfl) ((comultiplication (k := k) (C := C)) f) c
    _ = _ := by rw [comultiplication_coefficient, one_mul]

theorem right_counit :
    (Algebra.TensorProduct.productMap (AlgHom.id k (C → k))
      (ComponentAlgebra.pointOne (T := C → k) counit)).comp (comultiplication (k := k) (C := C)) = AlgHom.id k (C → k) := by
  apply AlgHom.ext
  intro f
  funext c
  change Algebra.TensorProduct.productMap (AlgHom.id k (C → k)) (ComponentAlgebra.pointOne (T := C → k) (counit (k := k) (C := C)))
    ((comultiplication (k := k) (C := C)) f) c = f c
  calc
    _ = (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) f) (c,1) :=
      ComponentCoordinate.productMap_coordinate (AlgHom.id k (C → k)) (pairEquiv (k := k) (C := C)).toAlgHom
        (mixedEquiv_tmul) _ _ id (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl) ((comultiplication (k := k) (C := C)) f) c
    _ = _ := by rw [comultiplication_coefficient, mul_one]

theorem left_antipode :
    (Algebra.TensorProduct.productMap antipode (AlgHom.id k (C → k))).comp (comultiplication (k := k) (C := C)) =
      ComponentAlgebra.pointOne (T := C → k) counit := by
  apply AlgHom.ext
  intro f
  funext c
  change Algebra.TensorProduct.productMap (antipode (k := k) (C := C)) (AlgHom.id k (C → k))
    ((comultiplication (k := k) (C := C)) f) c = f 1
  calc
    _ = (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) f) (c⁻¹,c) :=
      ComponentCoordinate.productMap_coordinate (AlgHom.id k (C → k)) (pairEquiv (k := k) (C := C)).toAlgHom
        (mixedEquiv_tmul) _ _ Inv.inv id (fun _ _ => rfl) (fun _ _ => rfl) ((comultiplication (k := k) (C := C)) f) c
    _ = _ := by rw [comultiplication_coefficient, inv_mul_cancel]

theorem right_antipode :
    (Algebra.TensorProduct.productMap (AlgHom.id k (C → k)) antipode).comp (comultiplication (k := k) (C := C)) =
      ComponentAlgebra.pointOne (T := C → k) counit := by
  apply AlgHom.ext
  intro f
  funext c
  change Algebra.TensorProduct.productMap (AlgHom.id k (C → k)) (antipode (k := k) (C := C))
    ((comultiplication (k := k) (C := C)) f) c = f 1
  calc
    _ = (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) f) (c,c⁻¹) :=
      ComponentCoordinate.productMap_coordinate (AlgHom.id k (C → k)) (pairEquiv (k := k) (C := C)).toAlgHom
        (mixedEquiv_tmul) _ _ id Inv.inv (fun _ _ => rfl) (fun _ _ => rfl) ((comultiplication (k := k) (C := C)) f) c
    _ = _ := by rw [comultiplication_coefficient, mul_inv_cancel]

theorem left_iteration (w : (C → k) ⊗[k] (C → k)) (c d t : C) :
    (tripleEquiv (k := k) (C := C)) (Algebra.TensorProduct.map (comultiplication (k := k) (C := C)) (AlgHom.id k (C → k)) w) ((c,d),t) =
      (pairEquiv (k := k) (C := C)) w (c*d,t) := by
  exact ComponentCoordinate.tensorMap_coordinate (AlgHom.id k (C → k))
    (pairEquiv (k := k) (C := C)).toAlgHom (AlgHom.id k (C → k))
    (pairEquiv (k := k) (C := C)).toAlgHom (tripleEquiv (k := k) (C := C)).toAlgHom
    mixedEquiv_tmul (fun w f p t => tripleEquiv_tmul w f p.1 p.2 t)
    (comultiplication (k := k) (C := C)) (AlgHom.id k (C → k))
    (fun p => p.1*p.2) id (fun f p => comultiplication_coefficient f p.1 p.2)
    (fun _ _ => rfl) w (c,d) t

theorem right_iteration (w : (C → k) ⊗[k] (C → k)) (c d t : C) :
    (tripleEquiv (k := k) (C := C)) ((Algebra.TensorProduct.assoc k k k (C → k) (C → k) (C → k)).symm
      (Algebra.TensorProduct.map (AlgHom.id k (C → k)) (comultiplication (k := k) (C := C)) w)) ((c,d),t) =
      (pairEquiv (k := k) (C := C)) w (c,d*t) :=
  ComponentCoordinate.rightIterate_coordinate (AlgHom.id k (C → k)) (pairEquiv (k := k) (C := C)).toAlgHom (tripleEquiv (k := k) (C := C)).toAlgHom
    mixedEquiv_tmul tripleEquiv_tmul (comultiplication (k := k) (C := C)) (fun c d => c*d) comultiplication_coefficient w c d t

theorem coassociativity :
    (Algebra.TensorProduct.map (comultiplication (k := k) (C := C)) (AlgHom.id k (C → k))).comp (comultiplication (k := k) (C := C)) =
    (Algebra.TensorProduct.assoc k k k (C → k) (C → k) (C → k)).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k (C → k)) (comultiplication (k := k) (C := C))).comp (comultiplication (k := k) (C := C))) := by
  apply AlgHom.ext
  intro f
  apply (tripleEquiv (k := k) (C := C)).injective
  funext p
  rcases p with ⟨⟨c,d⟩,t⟩
  change (tripleEquiv (k := k) (C := C)) (Algebra.TensorProduct.map (comultiplication (k := k) (C := C)) (AlgHom.id k (C → k)) ((comultiplication (k := k) (C := C)) f)) ((c,d),t) =
    (tripleEquiv (k := k) (C := C)) ((Algebra.TensorProduct.assoc k k k (C → k) (C → k) (C → k)).symm
      (Algebra.TensorProduct.map (AlgHom.id k (C → k)) (comultiplication (k := k) (C := C)) ((comultiplication (k := k) (C := C)) f))) ((c,d),t)
  rw [left_iteration, right_iteration, comultiplication_coefficient, comultiplication_coefficient, mul_assoc]

/-- Function-algebra point group from the proved entire Hopf equations. -/
def algebraPointsGroup (T : Type u) [CommRing T] [Algebra k T] : Group ((C → k) →ₐ[k] T) :=
  ComponentAlgebra.groupStructure (comultiplication (k := k) (C := C)) counit antipode left_counit right_counit left_antipode coassociativity



attribute [local instance] algebraPointsGroup

/-- Scalar-algebra point maps preserve the proved function operations. -/
def algebraPointsMap {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (φ : T →ₐ[k] U) :
    letI := algebraPointsGroup (k := k) (C := C) T
    letI := algebraPointsGroup (k := k) (C := C) U
    ((C → k) →ₐ[k] T) →* ((C → k) →ₐ[k] U) := by
  letI := algebraPointsGroup (k := k) (C := C) T
  letI := algebraPointsGroup (k := k) (C := C) U
  exact { toFun := fun f => φ.comp f
          map_one' := ComponentAlgebra.pointOne_postcompose (counit (k := k) (C := C)) φ
          map_mul' := fun f g => ComponentAlgebra.pointMul_postcompose (comultiplication (k := k) (C := C)) φ f g }

/-- Group-valued presheaf on all schemes, including nonaffine tests. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := by
    letI := algebraPointsGroup (k := k) (C := C) (NaiveOrthogonal.globalRing X.unop)
    exact GrpCat.of ((C → k) →ₐ[k] NaiveOrthogonal.globalRing X.unop)
  map f := GrpCat.ofHom (algebraPointsMap (C := C) (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply AlgHom.ext
    intro b
    simp [algebraPointsMap, NaiveOrthogonal.globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro h
    apply AlgHom.ext
    intro b
    change ((g.unop.left ≫ f.unop.left).appTop.hom) (h b) =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (h b))
    rw [Scheme.Hom.comp_appTop]
    rfl

/-- Gamma-Spec representation of the proved function groups. -/
def represented : (pointPresheaf (k := k) (C := C) ⋙ forget GrpCat).RepresentableBy
    (AffineEtaleReduction.affine (A := k) (C → k)) where
  homEquiv {X} := NaiveOrthogonal.affineOverHomEquiv (C → k) X
  homEquiv_comp f g := by
    change NaiveOrthogonal.affineOverHomEquiv (C → k) _ (f ≫ g) =
      (NaiveOrthogonal.globalPullback f).comp (NaiveOrthogonal.affineOverHomEquiv (C → k) _ g)
    exact NaiveOrthogonal.affineOverHomEquiv_comp (C → k) f g

/-- Scheme group from the finite group C and proved full Hopf laws. -/
def schemeGroup : GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf (k := k) (C := C)) represented

/-- Every scheme test retains all coordinate group operations. -/
def schemePoints (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := schemeGroup (k := k) (C := C)
    letI := algebraPointsGroup (k := k) (C := C) (NaiveOrthogonal.globalRing X)
    (X ⟶ AffineEtaleReduction.affine (A := k) (C → k)) ≃*
      ((C → k) →ₐ[k] NaiveOrthogonal.globalRing X) := by
  letI := schemeGroup (k := k) (C := C)
  letI := algebraPointsGroup (k := k) (C := C) (NaiveOrthogonal.globalRing X)
  exact { toEquiv := (represented (k := k) (C := C)).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf (k := k) (C := C))
            represented).hom.app (op X)).hom.map_mul }

theorem schemePoints_mul (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := schemeGroup (k := k) (C := C)
    ∀ f g : X ⟶ AffineEtaleReduction.affine (A := k) (C → k),
      NaiveOrthogonal.affineOverHomEquiv (C → k) X (f*g) =
        (Algebra.TensorProduct.productMap (NaiveOrthogonal.affineOverHomEquiv (C → k) X f)
          (NaiveOrthogonal.affineOverHomEquiv (C → k) X g)).comp (comultiplication (k := k) (C := C)) := by
  letI := schemeGroup (k := k) (C := C)
  intro f g
  exact (schemePoints (k := k) (C := C) X).map_mul f g

/-- Categorical product has the entire group multiplication coordinates. -/
theorem schemeGroup_multiplication :
    letI := schemeGroup (k := k) (C := C)
    ComponentAffine.tensorComparison (C → k) ≫ μ[AffineEtaleReduction.affine (A := k) (C → k)] =
      AffineEtaleReduction.affineMap (comultiplication (k := k) (C := C)) := by
  letI := schemeGroup (k := k) (C := C)
  exact ComponentAffine.multiplication_tensor (C → k) comultiplication (schemePoints_mul _)


/-- Evaluation at the group identity, as a scheme unit. -/
def unitOver : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶
    AffineEtaleReduction.affine (A := k) (C → k) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (C → k))) = 𝟙 _
    rw [← Spec.map_comp]
    have hc : CommRingCat.ofHom (algebraMap k (C → k)) ≫
        CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom = 𝟙 (CommRingCat.of k) := by
      ext a
      exact (counit (k := k) (C := C)).commutes a
    rw [hc]
    exact Spec.map_id (CommRingCat.of k))

/-- Represented scheme group unit has all identity coefficients. -/
theorem schemeGroup_unit :
    letI := schemeGroup (k := k) (C := C)
    (η[AffineEtaleReduction.affine (A := k) (C → k)]).left =
      Spec.map (CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom) := by
  letI := schemeGroup (k := k) (C := C)
  letI := algebraPointsGroup (k := k) (C := C)
    (NaiveOrthogonal.globalRing (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))))
  have h : η[AffineEtaleReduction.affine (A := k) (C → k)] = unitOver (k := k) (C := C) := by
    apply (represented (k := k) (C := C)).homEquiv.injective
    change (represented (k := k) (C := C)).homEquiv
      ((represented (k := k) (C := C)).homEquiv.symm 1) = _
    rw [Equiv.apply_symm_apply]
    change ComponentAlgebra.pointOne (counit (k := k) (C := C)) =
      NaiveOrthogonal.affineOverHomEquiv (C → k) _ (unitOver (k := k) (C := C))
    apply AlgHom.ext
    intro f
    have hp := congrArg (fun z : CommRingCat.of (C → k) ⟶
      NaiveOrthogonal.globalRing (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) => z f)
      (NaiveOrthogonal.globalHomEquiv_spec_comp (Spec (.of k)) (.of (C → k)) (.of k)
        (𝟙 _) (CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom))
    change NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of (C → k))
      (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom)) f =
        NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of k) (𝟙 _)
          ((counit (k := k) (C := C)) f) at hp
    simp only [Category.id_comp] at hp
    change NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of k) (𝟙 _)
      ((counit (k := k) (C := C)) f) =
        NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of (C → k))
          (Spec.map (CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom)) f
    exact hp.symm
  exact congrArg (fun z => z.left) h

/-- Extracted counit is EXACTLY the group identity evaluation. -/
theorem extracted_counit_eq :
    letI := schemeGroup (k := k) (C := C)
    AffineEtaleReduction.counit (A := k) (C → k) = counit (k := k) (C := C) := by
  letI := schemeGroup (k := k) (C := C)
  apply AlgHom.ext
  intro f
  have h : CommRingCat.ofHom (AffineEtaleReduction.counit (A := k) (C → k)).toRingHom =
      CommRingCat.ofHom (counit (k := k) (C := C)).toRingHom := by
    apply Spec.map_injective
    rw [← ComponentAffine.extracted_counit, schemeGroup_unit]
  exact congrArg (fun z : CommRingCat.of (C → k) ⟶ CommRingCat.of k => z f) h

/-- Extracted entire categorical product is EXACTLY the group comultiplication. -/
theorem extracted_comultiplication_eq :
    letI := schemeGroup (k := k) (C := C)
    AffineEtaleReduction.comultiplication (A := k) (C → k) =
      comultiplication (k := k) (C := C) := by
  letI := schemeGroup (k := k) (C := C)
  have h := (ComponentAffine.extracted_comultiplication (k := k) (B := C → k)).symm.trans
    (schemeGroup_multiplication (k := k) (C := C))
  have h' := congrArg (AffineEtaleReduction.coordinates (C → k)) h
  simpa only [AffineEtaleReduction.coordinates_affineMap] using h'


/-- Categorical inverse retains the whole inverse-class operation. -/
theorem schemeGroup_inverse :
    letI := schemeGroup (k := k) (C := C)
    (ι[AffineEtaleReduction.affine (A := k) (C → k)]).left =
      Spec.map (CommRingCat.ofHom (antipode (k := k) (C := C)).toRingHom) := by
  letI := schemeGroup (k := k) (C := C)
  letI := algebraPointsGroup (k := k) (C := C)
    (NaiveOrthogonal.globalRing (AffineEtaleReduction.affine (A := k) (C → k)))
  have h : ι[AffineEtaleReduction.affine (A := k) (C → k)] =
      AffineEtaleReduction.affineMap (antipode (k := k) (C := C)) := by
    apply (represented (k := k) (C := C)).homEquiv.injective
    change (represented (k := k) (C := C)).homEquiv
      ((represented (k := k) (C := C)).homEquiv.symm
        ((represented (k := k) (C := C)).homEquiv (𝟙 _))⁻¹) = _
    rw [Equiv.apply_symm_apply]
    change (NaiveOrthogonal.affineOverHomEquiv (C → k) _ (𝟙 _)).comp
      (antipode (k := k) (C := C)) =
        NaiveOrthogonal.affineOverHomEquiv (C → k) _
          (AffineEtaleReduction.affineMap (antipode (k := k) (C := C)))
    simpa only [Category.id_comp] using
      (ComponentAffine.coordinates_spec_comp (C → k) (C → k)
        (AffineEtaleReduction.affine (A := k) (C → k)) (𝟙 _) (antipode (k := k) (C := C))).symm
  exact congrArg (fun z => z.left) h

end LocalDensityMass.FiniteFunctionGroup
