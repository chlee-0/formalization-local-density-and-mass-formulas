import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupFiberNeighborhood
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

/-! Complete left scalar tensor isomorphism and first projection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.LeftTensorGroup
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (K : Type u) [Field K] [Algebra k K]

/-- Cartesian field pullback and left tensor coordinates. -/
def iso : GroupFiberNeighborhood.fiberObject (A := k) R K ≅ affine (A := K) (K ⊗[k] R) := by
  letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  exact (GroupFiberNeighborhood.tensorOverIso (A := k) R K).trans
    (ComponentAffine.algebraIso (Algebra.TensorProduct.commRight k K R))

omit [GrpObj (affine (A := k) R)] in
/-- Entire first projection, retaining every coordinate. -/
theorem iso_inv_fst :
    (iso (k := k) R K).inv.left ≫ pullback.fst (affine (A := k) R).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := k) K) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom) := by
  change Spec.map _ ≫ (pullbackSpecIso k R K).inv ≫ pullback.fst _ _ = _
  rw [pullbackSpecIso_inv_fst,← Spec.map_comp]
  rfl

end LocalDensityMass.LeftTensorGroup
