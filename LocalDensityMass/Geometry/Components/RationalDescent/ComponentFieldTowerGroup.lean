import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentTensorPointsCore
import LocalDensityMass.Geometry.Components.RationalDescent.LinearAlgebraComponentFieldTowerCoordinates

/-! Identity/tower group compatibility via all-test pullback point groups.
The existing tensorGroup structures are retained. No group is transferred along
an arbitrary set equivalence or supplied operation law. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentFieldGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
section TensorPoints
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
variable (K : Type u) [Field K] [Algebra A K]
variable [GrpObj (AffineEtaleReduction.affine (A := A) R)]
local instance pointRight : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
local instance pointGroup : GrpObj (AffineEtaleReduction.affine (A := K) (R ⊗[A] K)) :=
  GroupFiberNeighborhood.tensorGroup (A := A) R K



end TensorPoints

section Tower
variable {k K E B : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [CommRing B] [Algebra k B] [GrpObj (AffineEtaleReduction.affine (A := k) B)]
local instance towerRight : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance directRight : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance iteratedRight : Algebra E ((B ⊗[k] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance middleGroup : GrpObj (AffineEtaleReduction.affine (A := K) (B ⊗[k] K)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B K
local instance directGroup : GrpObj (AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B E
local instance iteratedGroup : GrpObj (AffineEtaleReduction.affine (A := E) ((B ⊗[k] K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (B ⊗[k] K) E

/-- The genuine field tower gives equality of entire base-scheme maps. -/
theorem scalarBaseMap_tower :
    GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) K =
      GroupFiberNeighborhood.scalarBaseMap (A := k) E := by
  change Spec.map (CommRingCat.ofHom (algebraMap K E)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact (IsScalarTower.algebraMap_apply k K E a).symm

/-- Same iterated group points recovered by TWO scalar pullbacks. -/
def iteratedPoints (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) ((B ⊗[k] K) ⊗[K] E)) ≃*
      (Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) E) ⟶
        AffineEtaleReduction.affine (A := k) B) := by
  let Y := Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E)
  let e := ScalarFiber.testMapIso (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) E)
    ((X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E) ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) K)
    (by rw [Category.assoc, scalarBaseMap_tower])
  exact ((tensorPoints (A := K) (B ⊗[k] K) E X).trans
    (tensorPoints (A := k) B K Y)).trans
    (ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := k) B) e)

theorem iteratedPoints_left (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) ((B ⊗[k] K) ⊗[K] E)) :
    (iteratedPoints (k := k) (K := K) X p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : B ⊗[k] K →+* (B ⊗[k] K) ⊗[K] E)) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] K)) := by
  change 𝟙 X.left ≫ (tensorPoints B K _ (tensorPoints (B ⊗[k] K) E X p)).left = _
  rw [Category.id_comp, tensorPoints_left, tensorPoints_left, Category.assoc]

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] in
/-- Entire projection of the canonical tower iso equals the direct one. -/
theorem towerIso_hom_comp_projection :
    (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom.left ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : B ⊗[k] K →+* (B ⊗[k] K) ⊗[K] E)) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] K)) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] E)) := by
  change Spec.map (CommRingCat.ofHom
      (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := E) (B := B)).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : B ⊗[k] K →+* (B ⊗[k] K) ⊗[K] E)) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] K)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext b
  exact ComponentFieldTower.towerEquiv_tmul_one_tmul_one b

/-- Every point of the canonical tower iso has its same value. -/
theorem towerPoints_square (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) :
    iteratedPoints (k := k) (K := K) X
      (p ≫ (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom) =
      tensorPoints B E X p := by
  apply Over.OverMorphism.ext
  rw [iteratedPoints_left, tensorPoints_left, Over.comp_left]
  rw [← towerIso_hom_comp_projection (k := k) (K := K) (E := E) (B := B)]
  simp only [Category.assoc]

/-- Entire product law on every test scheme follows from point MulEquivs. -/
theorem towerPoints_mul (X : Over (Spec (.of E)))
    (p q : X ⟶ AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) :
    (p*q) ≫ (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom =
      (p ≫ (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom) *
      (q ≫ (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom) := by
  apply (iteratedPoints (k := k) (K := K) X).injective
  rw [towerPoints_square, map_mul, map_mul, towerPoints_square, towerPoints_square]

/-- Categorical group law for same canonical iso and RETAINED iterated group. -/
theorem towerIso_isMonHom :
    IsMonHom (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom where
  one_hom := by
    change (1 : 𝟙_ (Over (Spec (.of E))) ⟶ AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) ≫ _ = 1
    apply (iteratedPoints (k := k) (K := K) _).injective
    rw [towerPoints_square, map_one, map_one]
  mul_hom := by
    rw [MonObj.mul_eq_mul]
    rw [towerPoints_mul, Hom.mul_def]
    congr 1
end Tower
section Identity
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
local instance identityRight : Algebra k (B ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
local instance identityGroup : GrpObj (AffineEtaleReduction.affine (A := k) (B ⊗[k] k)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B k

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] in
/-- The base-field identity has the identity Spec map. -/
theorem scalarBaseMap_identity : GroupFiberNeighborhood.scalarBaseMap (A := k) k = 𝟙 _ :=
  Spec.map_id _

/-- Same identity-field group on every test, through tensor projections. -/
def identityPoints (X : Over (Spec (.of k))) :
    (X ⟶ AffineEtaleReduction.affine (A := k) (B ⊗[k] k)) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := k) B) := by
  let e : X ≅ Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) k) :=
    Over.isoMk (Iso.refl X.left) (by
      change 𝟙 X.left ≫ (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) k) = X.hom
      rw [Category.id_comp, scalarBaseMap_identity]
      exact Category.comp_id X.hom)
  exact (tensorPoints B k X).trans (ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := k) B) e)

theorem identityPoints_left (X : Over (Spec (.of k)))
    (p : X ⟶ AffineEtaleReduction.affine (A := k) (B ⊗[k] k)) :
    (identityPoints X p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] k)) := by
  change 𝟙 X.left ≫ (tensorPoints B k X p).left = _
  rw [Category.id_comp, tensorPoints_left]

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] in
/-- Entire first projection of the same canonical identity iso. -/
theorem identityIso_projection :
    (ComponentFieldTower.identityIso (k := k) (B := B)).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] k)) = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom
      (ComponentFieldTower.identityEquiv (k := k) (B := B)).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] k)) = 𝟙 _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] k) ≫
      CommRingCat.ofHom (ComponentFieldTower.identityEquiv (k := k) (B := B)).toAlgHom.toRingHom = 𝟙 (CommRingCat.of B) := by
    apply CommRingCat.hom_ext
    ext b
    exact one_smul k b
  rw [h]
  exact Spec.map_id _

/-- All-scheme points identify the canonical identity map. -/
theorem identityPoints_square (X : Over (Spec (.of k)))
    (p : X ⟶ AffineEtaleReduction.affine (A := k) B) :
    identityPoints X (p ≫ (ComponentFieldTower.identityIso (k := k) (B := B)).hom) = p := by
  apply Over.OverMorphism.ext
  rw [identityPoints_left, Over.comp_left, Category.assoc, identityIso_projection, Category.comp_id]

/-- Whole product law from the retained identity-field point MulEquiv. -/
theorem identityPoints_mul (X : Over (Spec (.of k)))
    (p q : X ⟶ AffineEtaleReduction.affine (A := k) B) :
    (p*q) ≫ (ComponentFieldTower.identityIso (k := k) (B := B)).hom =
      (p ≫ (ComponentFieldTower.identityIso (k := k) (B := B)).hom) *
      (q ≫ (ComponentFieldTower.identityIso (k := k) (B := B)).hom) := by
  apply (identityPoints X).injective
  rw [identityPoints_square, map_mul, identityPoints_square, identityPoints_square]

/-- Categorical identity-field group compatibility, without changing tensorGroup. -/
theorem identityIso_isMonHom :
    IsMonHom (ComponentFieldTower.identityIso (k := k) (B := B)).hom where
  one_hom := by
    change (1 : 𝟙_ (Over (Spec (.of k))) ⟶ AffineEtaleReduction.affine (A := k) B) ≫ _ = 1
    apply (identityPoints _).injective
    rw [identityPoints_square, map_one]
  mul_hom := by
    rw [MonObj.mul_eq_mul, identityPoints_mul, Hom.mul_def]
    congr 1
end Identity

end LocalDensityMass.ComponentFieldGroup
