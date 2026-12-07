import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingGroup
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingCommutativeGroup
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k M : Type u) [Field k] [CharP k 2] [AddCommGroup M] [Module k M] (F : M →+ M)
local instance : GrpObj (AffineEtaleReduction.affine (A := k) (Coordinate k M F)) := group k M F

theorem inverse_identity :
    (𝟙 (AffineEtaleReduction.affine (A := k) (Coordinate k M F)))⁻¹ = 𝟙 _ := by
  change ι[AffineEtaleReduction.affine (A := k) (Coordinate k M F)] = 𝟙 _
  calc
    ι[AffineEtaleReduction.affine (A := k) (Coordinate k M F)] =
        AffineEtaleReduction.affineMap (AlgHom.id k (Coordinate k M F)) :=
      AffineHopfRepresentation.group_inverse (Coordinate k M F) (delta k M F) (epsilon k M F)
        (AlgHom.id k _) (counit_left k M F) (counit_right k M F) (antipode k M F) (coassociativity k M F)
    _ = 𝟙 _ := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _

theorem point_inverse (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ AffineEtaleReduction.affine (A := k) (Coordinate k M F)) : p⁻¹ = p := by
  have h := congrArg (fun f => p ≫ f) (inverse_identity k M F)
  simpa only [GrpObj.comp_inv,Category.comp_id] using h

theorem point_comm (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ AffineEtaleReduction.affine (A := k) (Coordinate k M F)) : p*q = q*p := by
  have h := mul_inv_rev p q
  simpa only [point_inverse] using h

/-- Every image subgroup is normal on every scheme test, without a smoothness
or reducedness assumption on the subgroup or receiving scheme. -/
theorem image_normal {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
    (j : H ⟶ AffineEtaleReduction.affine (A := k) (Coordinate k M F)) [IsMonHom j]
    (X : Over (NaiveOrthogonal.Base (A := k))) : (GroupSchemeKernel.pointHom j X).range.Normal := by
  constructor
  intro n hn g
  have he : g*n*g⁻¹ = n := by rw [point_comm k M F X g n]; simp only [mul_assoc,mul_inv_cancel,mul_one]
  simpa only [he] using hn
end LocalDensityMass.FrobeniusEnvelopingCommutativeGroup
