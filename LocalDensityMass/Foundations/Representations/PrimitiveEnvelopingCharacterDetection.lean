import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingPrimitiveEquivalence
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingCommutativeGroup
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.RightInvariantAffineCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.PrimitiveEnvelopingCharacterDetection
open PrimitiveFrobeniusCoordinates PrimitiveEnvelopingEvaluation
universe u
attribute [local instance] Over.cartesianMonoidalCategory
local instance gaGroup {k : Type u} [CommRing k] : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

/-- Zero-coordinate character is the unit on the whole scheme. -/
theorem map_zero {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
    [GrpObj (AffineEtaleReduction.affine (A := k) R)] :
    AffinePrimitiveAdditiveMap.map (k := k) R 0 = 1 := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k (AffineEtaleReduction.affine (A := k) R)).injective
  change (AdditiveGroupScheme.schemePointsMulEquiv k _ (AffinePrimitiveAdditiveMap.map R 0)).toAdd =
    (AdditiveGroupScheme.schemePointsMulEquiv k _ 1).toAdd
  have h := AffinePrimitiveAdditiveMap.point_value (k := k) R 0
    (AffineEtaleReduction.affine (A := k) R) (𝟙 _)
  simpa only [Category.id_comp,_root_.map_zero,AdditiveGroupScheme.schemePoints_one] using h

variable (k R : Type u) [Field k] [CharP k 2] [CommRing R] [HopfAlgebra k R]
local instance : GrpObj (AffineEtaleReduction.affine (A := k) (CoordinateAlgebra k R)) :=
  FrobeniusEnvelopingGroup.group k (Carrier k R) (frobenius k R)

/-- Canonical and represented multiplication retain the same whole tensor. -/
theorem extracted_delta : AffineEtaleReduction.comultiplication (A := k) (CoordinateAlgebra k R) =
    FrobeniusEnvelopingGroup.delta k (Carrier k R) (frobenius k R) := by
  apply (AffineEtaleReduction.coordinatesEquiv (CoordinateAlgebra k R)).symm.injective
  exact (ComponentAffine.extracted_comultiplication (B := CoordinateAlgebra k R)).symm.trans
    (FrobeniusEnvelopingGroup.group_multiplication_tensor k _ _)

/-- The canonical evaluation detects every group character TO Ga.
No whole evaluation injection or quotient certificate is used. -/
theorem character_zero (f : AffineEtaleReduction.affine (A := k) (CoordinateAlgebra k R) ⟶
    AdditiveGroupScheme.object k) [IsMonHom f]
    (hf : AffineEtaleReduction.affineMap (evaluation k R) ≫ f = 1) : f = 1 := by
  let x := (AffineEtaleReduction.coordinates (AdditiveGroupScheme.Ring k) f)
    (AdditiveGroupScheme.coordinate k)
  have hxmap : AffinePrimitiveAdditiveMap.map (k := k) (CoordinateAlgebra k R) x = f :=
    AffinePrimitiveAdditiveMap.map_coordinate _ f
  letI : IsMonHom (AffinePrimitiveAdditiveMap.map (k := k) (CoordinateAlgebra k R) x) := by
    rw [hxmap]; infer_instance
  have hx := AffinePrimitiveAdditiveMap.comul_of_isMonHom (k := k) (CoordinateAlgebra k R) x
  rw [extracted_delta] at hx
  have he : evaluation k R x = 0 := by
    have h := congrArg (fun q => (AdditiveGroupScheme.schemePointsMulEquiv k
      (AffineEtaleReduction.affine (A := k) R) q).toAdd) hf
    rw [← hxmap,AffinePrimitiveAdditiveMap.point_value,AdditiveGroupScheme.schemePoints_one,
      AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap] at h
    apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) R
    exact h.trans (_root_.map_zero _).symm
  have hz := PrimitiveEnvelopingPrimitiveEquivalence.primitive_eq_zero_of_evaluation k R x hx he
  rw [← hxmap,hz,map_zero]
end LocalDensityMass.PrimitiveEnvelopingCharacterDetection
