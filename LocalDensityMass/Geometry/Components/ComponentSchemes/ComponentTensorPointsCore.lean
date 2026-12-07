import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentAffineFieldBaseChange

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentFieldGroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
variable (K : Type u) [Field K] [Algebra A K]
variable [GrpObj (AffineEtaleReduction.affine (A := A) R)]
local instance langTensorRight : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
local instance langTensorGroup : GrpObj (AffineEtaleReduction.affine (A := K) (R ⊗[A] K)) :=
  GroupFiberNeighborhood.tensorGroup (A := A) R K
/-- Every test scheme recovers the point group through the real fibre. -/
def tensorPoints (X : Over (Spec (.of K))) :
    (X ⟶ AffineEtaleReduction.affine (A := K) (R ⊗[A] K)) ≃*
      (Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := A) K) ⟶
        AffineEtaleReduction.affine (A := A) R) := by
  letI := GroupFiberNeighborhood.fiberGroup (A := A) R K
  let e := GroupFiberNeighborhood.tensorOverIso (A := A) R K
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  let hi : IsMonHom e.symm.hom :=
    show IsMonHom e.inv from CategoryTheory.instIsMonHomInvOfHom e
  exact (@ScalarFiber.postIsoPoints _ _ _ _ _ e.symm hi X).trans
    (ScalarFiber.testPointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := A) K)
      (AffineEtaleReduction.affine (A := A) R) X)

/-- The point MulEquiv retains the entire first tensor-Spec projection. -/
theorem tensorPoints_left (X : Over (Spec (.of K)))
    (p : X ⟶ AffineEtaleReduction.affine (A := K) (R ⊗[A] K)) :
    (tensorPoints R K X p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[A] K)) := by
  change (p.left ≫ (pullbackSpecIso A R K).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A R)))
        (Spec.map (CommRingCat.ofHom (algebraMap A K))) = _
  rw [Category.assoc, pullbackSpecIso_inv_fst]
end LocalDensityMass.ComponentFieldGroup
