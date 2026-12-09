import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSplitCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerGroup

/-! Two-pullback group points and scalar recovery compatibility. Whole
first projections identify the retained group laws on all test schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.CompositeGroupPoints
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {B T U : Scheme.{u}} (d : T ⟶ B) (f : U ⟶ T) (g : U ⟶ B)
  (h : f ≫ d = g) (G : Over B) [GrpObj G] (H : Over T)
  (e : (Over.pullback d).obj G ≅ H)
/-- Residue-group tests recover base-group points through TWO pullbacks. -/
def points (X : Over U) :
    letI := GrpObj.ofIso e
    (Over.mk (X.hom ≫ f) ⟶ H) ≃* (Over.mk (X.hom ≫ g) ⟶ G) := by
  letI := GrpObj.ofIso e
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.symm.hom := show IsMonHom e.inv from inferInstance
  exact (ScalarFiber.postIsoPoints e.symm (Over.mk (X.hom ≫ f))).trans
    ((ScalarFiber.testPointsMulEquiv d G (Over.mk (X.hom ≫ f))).trans
      (ScalarFiber.preIsoPoints G (ScalarFiber.testMapIso (X.hom ≫ g) ((X.hom ≫ f) ≫ d)
        (by rw [Category.assoc, h]))))

/-- Every test retains the entire first base-projection. -/
theorem points_left (X : Over U) (p : Over.mk (X.hom ≫ f) ⟶ H) :
    (points d f g h G H e X p).left = p.left ≫ e.inv.left ≫ pullback.fst G.hom d := by
  change 𝟙 X.left ≫ ((p.left ≫ e.inv.left) ≫ pullback.fst G.hom d) = _
  simp only [Category.id_comp, Category.assoc]
end LocalDensityMass.CompositeGroupPoints

namespace LocalDensityMass.ComponentRecoveryGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k J E S R : Type u} [Field k] [Field J] [Field E]
  [Algebra k J] [Algebra k E] [Algebra J E] [IsScalarTower k J E]
  [CommRing S] [Algebra k S] [CommRing R] [Algebra J R]
  [GrpObj (AffineEtaleReduction.affine (A := k) S)]
  [GrpObj (AffineEtaleReduction.affine (A := J) R)]
local instance recoveryMiddleRight : Algebra J (S ⊗[k] J) := Algebra.TensorProduct.rightAlgebra
local instance recoveryDirectRight : Algebra E (S ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance recoveryIteratedRight : Algebra E ((S ⊗[k] J) ⊗[J] E) := Algebra.TensorProduct.rightAlgebra
local instance recoveryRight : Algebra E (R ⊗[J] E) := Algebra.TensorProduct.rightAlgebra
local instance recoveryMiddleGroup : GrpObj (AffineEtaleReduction.affine (A := J) (S ⊗[k] J)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) S J
local instance recoveryDirectGroup : GrpObj (AffineEtaleReduction.affine (A := E) (S ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) S E
local instance recoveryIteratedGroup : GrpObj (AffineEtaleReduction.affine (A := E) ((S ⊗[k] J) ⊗[J] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := J) (S ⊗[k] J) E
local instance recoveryGroup : GrpObj (AffineEtaleReduction.affine (A := E) (R ⊗[J] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := J) R E
variable (e : J ⊗[k] S ≃ₐ[J] R)

/-- Same old geometric algebra equivalence in the right scalar coordinates. -/
def oldRight : S ⊗[k] J ≃ₐ[J] R := (Algebra.TensorProduct.commRight k J S).symm.trans e

omit [GrpObj (AffineEtaleReduction.affine (A := k) S)] [GrpObj (AffineEtaleReduction.affine (A := J) R)] in
/-- Entire right recovery is the genuine old scalar map after canonical inverse tower recovery. -/
theorem rightExtend_hom :
    (ComponentRecovery.rightExtend (E := E) e).toAlgHom =
      (ComponentAffineField.coordinateMap E (oldRight e).toAlgHom).comp
        (ComponentFieldTower.towerEquiv (k := k) (K := J) (E := E) (B := S)).symm.toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    change ComponentRecovery.rightExtend (E := E) e (s ⊗ₜ[k] a) =
      ComponentAffineField.coordinateMap E (oldRight e).toAlgHom
        ((ComponentFieldTower.towerEquiv (k := k) (K := J) (E := E) (B := S)).symm (s ⊗ₜ[k] a))
    rw [ComponentRecovery.rightExtend_tmul, ComponentFieldTower.towerEquiv_symm_tmul]
    rfl

/-- Scalar maps and retained tower groups give the same recovery group morphism. -/
theorem rightExtend_isMonHom [IsMonHom (ComponentAffine.algebraIso (oldRight e)).hom] :
    IsMonHom (ComponentAffine.algebraIso (ComponentRecovery.rightExtend (E := E) e)).hom := by
  letI : IsMonHom (AffineEtaleReduction.affineMap (oldRight e).toAlgHom) :=
    show IsMonHom (ComponentAffine.algebraIso (oldRight e)).hom from inferInstance
  letI : IsMonHom (AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E (oldRight e).toAlgHom)) :=
    ComponentAffineField.coordinateMap_isMonHom E (oldRight e).toAlgHom
  letI hTower : IsMonHom (ComponentFieldTower.towerIso (k := k) (K := J) (E := E) (B := S)).hom :=
    ComponentFieldGroup.towerIso_isMonHom (k := k) (K := J) (E := E) (B := S)
  letI hTowerInv : IsMonHom (ComponentFieldTower.towerIso (k := k) (K := J) (E := E) (B := S)).inv :=
    CategoryTheory.instIsMonHomInvOfHom _
  change IsMonHom (AffineEtaleReduction.affineMap (ComponentRecovery.rightExtend (E := E) e).toAlgHom)
  rw [rightExtend_hom, AffineEtaleReduction.affineMap_comp]
  change IsMonHom (AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E (oldRight e).toAlgHom) ≫
    (ComponentFieldTower.towerIso (k := k) (K := J) (E := E) (B := S)).inv)
  exact CategoryTheory.instIsMonHomComp _ _
end LocalDensityMass.ComponentRecoveryGroup
