import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupIso
import LocalDensityMass.Foundations.Unipotence.UnitriangularCoordinateFactor

/-! Left scalar tensor group and whole affine test-point square. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.LeftTensorGroup
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (K : Type u) [Field K] [Algebra k K]

local instance fibreGroup : GrpObj (GroupFiberNeighborhood.fiberObject (A := k) R K) :=
  GroupFiberNeighborhood.fiberGroup (A := k) R K

/-- The same pulled-back group, transported through the tensor iso. -/
def groupObject : GrpObj (affine (A := K) (K ⊗[k] R)) := GrpObj.ofIso (iso (k := k) R K)
local instance leftGroup : GrpObj (affine (A := K) (K ⊗[k] R)) := groupObject (k := k) R K

variable (T : Type u) [CommRing T] [Algebra K T] [Algebra k T] [IsScalarTower k K T]
/-- Genuine MulEquiv on every affine receiving-algebra test. -/
def points : (affine (A := K) T ⟶ affine (A := K) (K ⊗[k] R)) ≃*
    (affine (A := k) T ⟶ affine (A := k) R) := by
  letI : IsMonHom (iso (k := k) R K).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (iso (k := k) R K).inv := CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom (iso (k := k) R K).symm.hom :=
    show IsMonHom (iso (k := k) R K).inv from inferInstance
  exact (ScalarFiber.postIsoPoints (iso (k := k) R K).symm (affine (A := K) T)).trans
    (IntegralCyclicScheme.points (A := k) R K T)

/-- Full scalar-point coordinate square; no reduced/flat/field test premise. -/
theorem points_coordinates (p : affine (A := K) T ⟶ affine (A := K) (K ⊗[k] R)) :
    points (k := k) R K T p = affineMap
      (((coordinates (K ⊗[k] R) p).restrictScalars k).comp Algebra.TensorProduct.includeRight) := by
  have hp : (points (k := k) R K T p).left =
      p.left ≫ (iso (k := k) R K).inv.left ≫
        pullback.fst (affine (A := k) R).hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) := by
    change (IntegralCyclicScheme.points (A := k) R K T (p ≫ (iso (k := k) R K).inv)).left = _
    rw [IntegralCyclicScheme.points_apply]
    rfl
  apply Over.OverMorphism.ext
  rw [hp,iso_inv_fst]
  have he := congrArg (fun q => q.left) (affineMap_coordinates (K ⊗[k] R) p)
  rw [← he]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl
end LocalDensityMass.LeftTensorGroup
