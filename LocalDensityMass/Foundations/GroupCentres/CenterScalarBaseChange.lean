import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenterGroup
import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupPoints

/-! Whole group centres commute with field scalar extension.
The two maps are constructed from universal point commutation,retaining
all infinitesimal equations. No reducedness or centre certificate is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.CenterScalarBaseChange
universe u
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (K : Type u) [Field K] [Algebra k K]
abbrev Initial := AffineGroupCenter.Ring (k := k) R
abbrev Scalar := K ⊗[k] R
abbrev Extended := K ⊗[k] Initial (k := k) R
local instance scalarGroup : GrpObj (affine (A := K) (Scalar (k := k) R K)) :=
  LeftTensorGroup.groupObject (k := k) R K
abbrev CoordinateAlgebra := AffineGroupCenter.Ring (k := K) (Scalar (k := k) R K)
local instance nativeTower : IsScalarTower k K (CoordinateAlgebra (k := k) R K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The scalar extension of the whole quotient map. -/
def extendedQuotient : Scalar (k := k) R K →ₐ[K] Extended (k := k) R K :=
  Algebra.TensorProduct.map (AlgHom.id K K) (AffineGroupCenter.quotient (k := k) R)

@[simp] theorem extendedQuotient_tmul (a : K) (r : R) :
    extendedQuotient (k := k) R K (a ⊗ₜ[k] r) = a ⊗ₜ[k] AffineGroupCenter.quotient (k := k) R r := rfl

/-- Universal centre equations give all scalar centre equations,
using receiving point groups and both scalar projections. -/
theorem extendedQuotient_central :
    AffineGroupCenter.ideal (k := K) (Scalar (k := k) R K) ≤
      RingHom.ker (extendedQuotient (k := k) R K) := by
  rw [AffineGroupCenter.ideal_le_ker_iff_central]
  intro S _ _ a q
  letI : Algebra k S := ((algebraMap K S).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := LeftTensorGroup.points (k := k) R K S
  apply e.injective
  change e (affineMap (a.comp (extendedQuotient (k := k) R K)) * q) =
    e (q * affineMap (a.comp (extendedQuotient (k := k) R K)))
  rw [map_mul,map_mul]
  have he : e (affineMap (a.comp (extendedQuotient (k := k) R K))) =
      affineMap (((a.restrictScalars k).comp
        (Algebra.TensorProduct.includeRight : Initial (k := k) R →ₐ[k] Extended (k := k) R K)).comp
          (AffineGroupCenter.quotient (k := k) R)) := by
    rw [LeftTensorGroup.points_coordinates,coordinates_affineMap]
    congr 1
  rw [he]
  exact (AffineGroupCenter.quotient_central (R := R) S
    ((a.restrictScalars k).comp Algebra.TensorProduct.includeRight) (e q)).eq

/-- Whole-centre quotient to the scalar extension of the centre. -/
def toExtended : CoordinateAlgebra (k := k) R K →ₐ[K] Extended (k := k) R K :=
  AffineGroupCenter.lift (extendedQuotient (k := k) R K) (extendedQuotient_central (k := k) R K)

theorem toExtended_quotient (z : Scalar (k := k) R K) :
    toExtended (k := k) R K (AffineGroupCenter.quotient (k := K) (Scalar (k := k) R K) z) =
      extendedQuotient (k := k) R K z := rfl

/-- The complete algebra map into the scalar centre. -/
def originalMap : R →ₐ[k] CoordinateAlgebra (k := k) R K :=
  ((AffineGroupCenter.quotient (k := K) (Scalar (k := k) R K)).restrictScalars k).comp
    Algebra.TensorProduct.includeRight

/-- Every receiving map from the centre induces its K-algebra
structure. The existing k-algebra structure is retained exactly. -/
theorem originalMap_central :
    AffineGroupCenter.ideal (k := k) R ≤ RingHom.ker (originalMap (k := k) R K) := by
  rw [AffineGroupCenter.ideal_le_ker_iff_central]
  intro S _ _ a q
  letI : Algebra K S := (a.toRingHom.comp (algebraMap K (CoordinateAlgebra (k := k) R K))).toAlgebra
  letI : IsScalarTower k K S := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap k S x = a (algebraMap k (CoordinateAlgebra (k := k) R K) x)
    exact (a.commutes x).symm)
  let aK : CoordinateAlgebra (k := k) R K →ₐ[K] S :=
    { a.toRingHom with commutes' := fun _ => rfl }
  let e := LeftTensorGroup.points (k := k) R K S
  have hc := (AffineGroupCenter.quotient_central (R := Scalar (k := k) R K)
    S aK (e.symm q)).eq
  have hh := congrArg e hc
  rw [map_mul,map_mul] at hh
  have he : e (affineMap (aK.comp (AffineGroupCenter.quotient (k := K) (Scalar (k := k) R K)))) =
      affineMap (a.comp (originalMap (k := k) R K)) := by
    rw [LeftTensorGroup.points_coordinates,coordinates_affineMap]
    congr 1
  rw [he,MulEquiv.apply_symm_apply] at hh
  exact hh

/-- The whole quotient factors into the scalar centre. -/
def originalLift : Initial (k := k) R →ₐ[k] CoordinateAlgebra (k := k) R K :=
  AffineGroupCenter.lift (originalMap (k := k) R K) (originalMap_central (k := k) R K)

theorem originalLift_quotient (r : R) :
    originalLift (k := k) R K (AffineGroupCenter.quotient (k := k) R r) =
      AffineGroupCenter.quotient (k := K) (Scalar (k := k) R K) ((1 : K) ⊗ₜ[k] r) := rfl

/-- The inverse map retains every scalar and quotient coefficient. -/
def toBaseChange : Extended (k := k) R K →ₐ[K] CoordinateAlgebra (k := k) R K :=
  Algebra.TensorProduct.lift (Algebra.ofId K (CoordinateAlgebra (k := k) R K))
    (originalLift (k := k) R K) (fun _ _ => Commute.all _ _)

theorem toBaseChange_tmul (a : K) (q : Initial (k := k) R) :
    toBaseChange (k := k) R K (a ⊗ₜ[k] q) =
      algebraMap K (CoordinateAlgebra (k := k) R K) a * originalLift (k := k) R K q := rfl

/-- Both whole composites are identities, not only identities on field points. -/
theorem toBaseChange_toExtended (z : CoordinateAlgebra (k := k) R K) :
    toBaseChange (k := k) R K (toExtended (k := k) R K z) = z := by
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a r =>
    change toBaseChange (k := k) R K (toExtended (k := k) R K
      (AffineGroupCenter.quotient (k := K) (Scalar (k := k) R K) (a ⊗ₜ[k] r))) = _
    rw [toExtended_quotient,extendedQuotient_tmul,toBaseChange_tmul,originalLift_quotient]
    change AffineGroupCenter.quotient (k := K) (Scalar (k := k) R K) (a ⊗ₜ[k] (1 : R)) * _ = _
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rfl

theorem toExtended_toBaseChange (z : Extended (k := k) R K) :
    toExtended (k := k) R K (toBaseChange (k := k) R K z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a q =>
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
    change toExtended (k := k) R K (toBaseChange (k := k) R K
      (a ⊗ₜ[k] AffineGroupCenter.quotient (k := k) R r)) = _
    rw [toBaseChange_tmul,map_mul,AlgHom.commutes,originalLift_quotient,
      toExtended_quotient,extendedQuotient_tmul]
    change (a ⊗ₜ[k] (1 : Initial (k := k) R)) * (1 ⊗ₜ[k] _) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rfl

def algebraIso : CoordinateAlgebra (k := k) R K ≃ₐ[K] Extended (k := k) R K :=
  AlgEquiv.ofAlgHom (toExtended (k := k) R K) (toBaseChange (k := k) R K)
    (by apply AlgHom.ext; intro z; exact toExtended_toBaseChange (k := k) R K z)
    (by apply AlgHom.ext; intro z; exact toBaseChange_toExtended (k := k) R K z)

/-- The entire quotient composition is the same extended quotient. -/
theorem algebraIso_quotient :
    (algebraIso (k := k) R K).toAlgHom.comp
      (AffineGroupCenter.quotient (k := K) (Scalar (k := k) R K)) =
        extendedQuotient (k := k) R K := by
  apply AlgHom.ext
  intro z
  exact toExtended_quotient (k := k) R K z

/-- Centre scheme and centre scalar tensor, with all nilpotents. -/
def tensorSchemeIso :
    AffineGroupCenter.object (k := K) (Scalar (k := k) R K) ≅
      affine (A := K) (Extended (k := k) R K) :=
  ComponentAffine.algebraIso (algebraIso (k := k) R K).symm

/-- Both whole scheme comparison maps retain the closed inclusion. -/
theorem tensorSchemeIso_inv_triangle :
    (tensorSchemeIso (k := k) R K).inv ≫
      AffineGroupCenter.inclusion (k := K) (Scalar (k := k) R K) =
        affineMap (extendedQuotient (k := k) R K) := by
  change affineMap (toExtended (k := k) R K) ≫ affineMap _ = _
  rw [← affineMap_comp]
  exact congrArg affineMap (algebraIso_quotient (k := k) R K)

theorem tensorSchemeIso_hom_triangle :
    (tensorSchemeIso (k := k) R K).hom ≫ affineMap (extendedQuotient (k := k) R K) =
      AffineGroupCenter.inclusion (k := K) (Scalar (k := k) R K) := by
  change affineMap (toBaseChange (k := k) R K) ≫ affineMap _ = affineMap _
  rw [← affineMap_comp]
  congr 1
  apply AlgHom.ext
  intro z
  change toBaseChange (k := k) R K (extendedQuotient (k := k) R K z) = _
  rw [← toExtended_quotient,toBaseChange_toExtended]

/-- The scalar pullback of the whole centre. -/
def schemeIso :
    AffineGroupCenter.object (k := K) (Scalar (k := k) R K) ≅
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj
        (AffineGroupCenter.object (k := k) R) :=
  (tensorSchemeIso (k := k) R K).trans (LeftTensorGroup.iso (k := k) (Initial (k := k) R) K).symm

end LocalDensityMass.CenterScalarBaseChange
