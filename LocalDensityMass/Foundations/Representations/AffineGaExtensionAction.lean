import LocalDensityMass.Foundations.FlatDescent.AffineGaExtensionDescent

/-! The kernel square constructs scalar action coordinates,inverse
whole difference maps and their naturality. No action/trivialization certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineGaExtensionAction
open AffineEtaleReduction AffineGaExtensionDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance actionGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) R S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
variable {T U : Type u} [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
  [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) R S)] in
def gaPoint (t : T) : affine (A := k) T ⟶ AdditiveGroupScheme.object k :=
  affineMap (MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => t)

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) R S)] in
theorem gaPoint_coordinate (t : T) :
    coordinates (AdditiveGroupScheme.Ring k) (gaPoint (k := k) t) (AdditiveGroupScheme.coordinate k) = t := by
  simp [gaPoint,AdditiveGroupScheme.coordinate]

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) R S)] in
theorem gaPoint_recover (d : affine (A := k) T ⟶ AdditiveGroupScheme.object k) :
    gaPoint (coordinates (AdditiveGroupScheme.Ring k) d (AdditiveGroupScheme.coordinate k)) = d := by
  conv_rhs => rw [← affineMap_coordinates (AdditiveGroupScheme.Ring k) d]
  unfold gaPoint
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨j⟩
  cases j
  simp [AdditiveGroupScheme.coordinate]

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) R S)] in
theorem gaPoint_natural (φ : T →ₐ[R] U) (t : T) :
    affineMap (φ.restrictScalars k) ≫ gaPoint t = gaPoint (φ t) := by
  unfold gaPoint
  rw [← affineMap_comp]
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) R S)] in
theorem point_injective : Function.Injective (point (k := k) R S (T := T)) := by
  intro a b h
  have hh := congrArg (coordinates S) h
  simp only [point,coordinates_affineMap] at hh
  apply AlgHom.ext
  intro s
  exact AlgHom.congr_fun hh s

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) R S)] in
theorem point_natural (φ : T →ₐ[R] U) (a : S →ₐ[R] T) :
    affineMap (φ.restrictScalars k) ≫ point R S a = point R S (φ.comp a) := by
  unfold point
  rw [← affineMap_comp]
  rfl

def actionPoint (a : S →ₐ[R] T) (t : T) : affine (A := k) T ⟶ affine (A := k) S :=
  point R S a * (gaPoint t ≫ i)

include hk in
theorem actionPoint_fibre (a : S →ₐ[R] T) (t : T) :
    actionPoint R S i a t ≫ projection (k := k) R S = point R S a ≫ projection (k := k) R S := by
  rw [actionPoint,MonObj.mul_comp,Category.assoc,
    GaExtensionDifference.kernel_identity (projection (k := k) R S) i hk,MonObj.comp_one,mul_one]

/-- Scalar base R is preserved by the action, not supplied. -/
def actionCoordinates (a : S →ₐ[R] T) (t : T) : S →ₐ[R] T where
  __ := (coordinates S (actionPoint R S i a t)).toRingHom
  commutes' r := by
    have h := actionPoint_fibre R S i hk a t
    conv_lhs at h => rw [← affineMap_coordinates S (actionPoint R S i a t)]
    change affineMap (coordinates S (actionPoint R S i a t)) ≫ affineMap (IsScalarTower.toAlgHom k R S) =
      affineMap (a.restrictScalars k) ≫ affineMap (IsScalarTower.toAlgHom k R S) at h
    rw [← affineMap_comp,← affineMap_comp] at h
    have he := congrArg (coordinates R) h
    simp only [coordinates_affineMap] at he
    have hr := AlgHom.congr_fun he r
    exact hr.trans (a.commutes r)

theorem actionCoordinates_point (a : S →ₐ[R] T) (t : T) :
    point R S (actionCoordinates R S i hk a t) = actionPoint R S i a t := by
  rw [point]
  convert affineMap_coordinates S (actionPoint R S i a t) using 1
  rfl

/-- Scalar action is the same categorical action used in canonicalIso. -/
theorem action_triangle (a : S →ₐ[R] T) (t : T) :
    CartesianMonoidalCategory.lift (point R S a) (gaPoint t) ≫ GaExtensionDifference.action i =
      actionPoint R S i a t := by
  simp only [GaExtensionDifference.action,MonObj.comp_mul,← Category.assoc,
    CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,actionPoint]

/-- Both universal projections identify the scalar action with canonical torsor iso. -/
theorem canonical_pair_triangle (a : S →ₐ[R] T) (t : T) :
    CartesianMonoidalCategory.lift (point R S a) (gaPoint t) ≫
      (GaExtensionDifference.canonicalIso (projection (k := k) R S) i hk).hom =
    pullback.lift (point R S a) (point R S (actionCoordinates R S i hk a t))
      (same_fibre R S a (actionCoordinates R S i hk a t)) := by
  apply pullback.hom_ext
  · simp only [GaExtensionDifference.canonicalIso,Category.assoc,GaExtensionDifference.toPair_fst,
      CartesianMonoidalCategory.lift_fst,pullback.lift_fst]
  · simp only [GaExtensionDifference.canonicalIso,Category.assoc,GaExtensionDifference.toPair_snd,
      pullback.lift_snd]
    rw [action_triangle,actionCoordinates_point]

theorem actionPoint_natural (φ : T →ₐ[R] U) (a : S →ₐ[R] T) (t : T) :
    affineMap (φ.restrictScalars k) ≫ actionPoint R S i a t =
      actionPoint R S i (φ.comp a) (φ t) := by
  simp only [actionPoint,MonObj.comp_mul,point_natural,← Category.assoc,gaPoint_natural]

theorem actionCoordinates_natural (φ : T →ₐ[R] U) (a : S →ₐ[R] T) (t : T) :
    φ.comp (actionCoordinates R S i hk a t) = actionCoordinates R S i hk (φ.comp a) (φ t) := by
  apply point_injective (k := k) R S
  rw [← point_natural,actionCoordinates_point,actionPoint_natural,actionCoordinates_point]

/-- Scalar action and Ga-kernel difference are inverse. -/
theorem scalarDifference_action (a : S →ₐ[R] T) (t : T) :
    scalarDifference R S i hk a (actionCoordinates R S i hk a t) = t := by
  have hd : gaPoint t = GaExtensionDifference.difference (projection (k := k) R S) i hk
      (point R S a) (point R S (actionCoordinates R S i hk a t))
      (same_fibre R S a (actionCoordinates R S i hk a t)) := by
    apply GaExtensionDifference.difference_unique
    rw [actionCoordinates_point,actionPoint,inv_mul_cancel_left]
  change coordinates (AdditiveGroupScheme.Ring k)
    (GaExtensionDifference.difference _ _ _ _ _ _) (AdditiveGroupScheme.coordinate k) = t
  rw [← hd,gaPoint_coordinate]

theorem action_scalarDifference (a b : S →ₐ[R] T) :
    actionCoordinates R S i hk a (scalarDifference R S i hk a b) = b := by
  apply point_injective (k := k) R S
  rw [actionCoordinates_point,actionPoint]
  have hg : gaPoint (scalarDifference R S i hk a b) =
      GaExtensionDifference.difference (projection (k := k) R S) i hk
        (point R S a) (point R S b) (same_fibre R S a b) := gaPoint_recover _
  rw [hg,GaExtensionDifference.difference_inclusion,mul_inv_cancel_left]

end LocalDensityMass.AffineGaExtensionAction
