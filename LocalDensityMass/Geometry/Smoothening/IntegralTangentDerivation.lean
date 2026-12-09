import LocalDensityMass.Foundations.LinearAlgebra.IdentityDualMatrix
import LocalDensityMass.Foundations.LatticeTheory.IntegralLogarithmicFrame
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Localization.Basic

/-! The physical Lie-lattice proof's translated dual-number point.
The localization is of the same algebra. No DVR,faithful-flatness,
norm/tensor or Lie-lattice equality is assumed or concluded here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing TrivSqZeroExt
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.DualScalarChange
variable (A T : Type u) [CommRing A] [CommRing T] [Algebra A T]

/-- The fixed scalar extension sends epsilon to the same epsilon. -/
def hom : DualNumber A →ₐ[A] DualNumber T :=
  DualNumber.lift ⟨(Algebra.ofId A (DualNumber T),DualNumber.eps),
    DualNumber.eps_mul_eps,fun _ => Commute.all _ _⟩

theorem coefficients (x : DualNumber A) :
    hom A T x = ⟨algebraMap A T x.fst,algebraMap A T x.snd⟩ := by
  change TrivSqZeroExt.inl (M := T) (algebraMap A T x.fst) +
    TrivSqZeroExt.inl (M := T) (algebraMap A T x.snd) * DualNumber.eps (R := T) = _
  apply TrivSqZeroExt.ext
  · change algebraMap A T x.fst + algebraMap A T x.snd * 0 = _
    rw [mul_zero,add_zero]
    rfl
  · change 0 + (algebraMap A T x.snd * 1 + 0 * 0) = _
    rw [mul_one,mul_zero,add_zero,zero_add]
    rfl
end LocalDensityMass.DualScalarChange

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance integralTangentSourceGroup : GrpObj (affine (A := A) ((L.geometricDilatationStage D m).carrier)) :=
  (L.geometricDilatationStage D m).group
variable (ell : (identityDifferential (A := A) ((L.geometricDilatationStage D m).carrier)) →ₗ[A] A)

/-- Identity tangent coordinates, not a supplied matrix witness. -/
def integralTangentDualCoordinates : ((L.geometricDilatationStage D m).carrier) →ₐ[A] DualNumber A where
  toFun r := ⟨(counit (A := A) ((L.geometricDilatationStage D m).carrier)) r,ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) r)⟩
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero (counit (A := A) ((L.geometricDilatationStage D m).carrier))
    · change ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) 0) = 0
      have h : IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) (0 : ((L.geometricDilatationStage D m).carrier)) = 0 := by
        simpa only [map_zero] using IdentityDifferential.d_algebraMap ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) (0 : A)
      rw [h,map_zero]
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one (counit (A := A) ((L.geometricDilatationStage D m).carrier))
    · change ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) 1) = 0
      have h : IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) (1 : ((L.geometricDilatationStage D m).carrier)) = 0 := by
        simpa only [map_one] using IdentityDifferential.d_algebraMap ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) (1 : A)
      rw [h,map_zero]
  map_add' r s := by
    apply TrivSqZeroExt.ext
    · exact map_add (counit (A := A) ((L.geometricDilatationStage D m).carrier)) r s
    · change ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) (r+s)) =
        ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) r) + ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) s)
      rw [IdentityDifferential.d_add,map_add]
  map_mul' r s := by
    apply TrivSqZeroExt.ext
    · exact map_mul (counit (A := A) ((L.geometricDilatationStage D m).carrier)) r s
    · change ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) (r*s)) =
        (counit (A := A) ((L.geometricDilatationStage D m).carrier)) r * ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) s) +
          ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) r) * (counit (A := A) ((L.geometricDilatationStage D m).carrier)) s
      rw [IdentityDifferential.d_mul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rw [mul_comm ((counit (A := A) ((L.geometricDilatationStage D m).carrier)) s)]
  commutes' a := by
    apply TrivSqZeroExt.ext
    · exact (counit (A := A) ((L.geometricDilatationStage D m).carrier)).commutes a
    · change ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) (algebraMap A ((L.geometricDilatationStage D m).carrier) a)) = 0
      rw [IdentityDifferential.d_algebraMap,map_zero]

def integralTangentDualPoint : affine (A := A) (DualNumber A) ⟶ affine (A := A) ((L.geometricDilatationStage D m).carrier) :=
  affineMap (L.integralTangentDualCoordinates D m ell)

theorem integralTangentDualPoint_reduction :
    affineMap (fstHom A A A) ≫ L.integralTangentDualPoint D m ell = 1 := by
  apply (coordinatesEquiv ((L.geometricDilatationStage D m).carrier)).injective
  change coordinates ((L.geometricDilatationStage D m).carrier) (affineMap (fstHom A A A) ≫
    affineMap (L.integralTangentDualCoordinates D m ell)) = coordinates ((L.geometricDilatationStage D m).carrier) 1
  rw [coordinates_comp,coordinates_affineMap]
  change (counit (A := A) ((L.geometricDilatationStage D m).carrier)) = coordinates ((L.geometricDilatationStage D m).carrier) 1
  rfl

variable (R : Type u) [CommRing R] [Algebra A R]

/-- Constant natural point times scalar extension of the A tangent. -/
def integralTranslatedDualPoint (psi : ((L.geometricDilatationStage D m).carrier) →ₐ[A] R) :
    affine (A := A) (DualNumber R) ⟶ affine (A := A) ((L.geometricDilatationStage D m).carrier) :=
  affineMap ((inlAlgHom A R R).comp psi) *
    (affineMap (DualScalarChange.hom A R) ≫ L.integralTangentDualPoint D m ell)

def integralTranslatedDualCoordinates (psi : ((L.geometricDilatationStage D m).carrier) →ₐ[A] R) : ((L.geometricDilatationStage D m).carrier) →ₐ[A] DualNumber R :=
  coordinates ((L.geometricDilatationStage D m).carrier) (L.integralTranslatedDualPoint D m ell R psi)

/-- The entire deformation reduces to the same natural point. -/
theorem integralTranslatedDualCoordinates_fst (psi : ((L.geometricDilatationStage D m).carrier) →ₐ[A] R) :
    (fstHom A R R).comp (L.integralTranslatedDualCoordinates D m ell R psi) = psi := by
  apply (coordinatesEquiv ((L.geometricDilatationStage D m).carrier)).symm.injective
  change affineMap ((fstHom A R R).comp
    (coordinates ((L.geometricDilatationStage D m).carrier) (L.integralTranslatedDualPoint D m ell R psi))) = affineMap psi
  rw [affineMap_comp,affineMap_coordinates]
  change affineMap (fstHom A R R) ≫ (affineMap ((inlAlgHom A R R).comp psi) *
    (affineMap (DualScalarChange.hom A R) ≫ L.integralTangentDualPoint D m ell)) = _
  rw [MonObj.comp_mul]
  have hc : affineMap (fstHom A R R) ≫ affineMap ((inlAlgHom A R R).comp psi) =
      affineMap psi := by
    rw [← affineMap_comp]
    congr 1
  have ht : affineMap (fstHom A R R) ≫ (affineMap (DualScalarChange.hom A R) ≫
      L.integralTangentDualPoint D m ell) = 1 := by
    apply (coordinatesEquiv ((L.geometricDilatationStage D m).carrier)).injective
    change coordinates ((L.geometricDilatationStage D m).carrier)
      (affineMap (fstHom A R R) ≫ (affineMap (DualScalarChange.hom A R) ≫
        L.integralTangentDualPoint D m ell)) =
      coordinates ((L.geometricDilatationStage D m).carrier) 1
    rw [coordinates_comp,coordinates_comp]
    change ((fstHom A R R).comp (DualScalarChange.hom A R)).comp
      (coordinates ((L.geometricDilatationStage D m).carrier) (L.integralTangentDualPoint D m ell)) = coordinates ((L.geometricDilatationStage D m).carrier) 1
    rw [show coordinates ((L.geometricDilatationStage D m).carrier) (L.integralTangentDualPoint D m ell) =
      L.integralTangentDualCoordinates D m ell from coordinates_affineMap ((L.geometricDilatationStage D m).carrier) _,coordinates_one]
    ext b
    change ((DualScalarChange.hom A R)
      (L.integralTangentDualCoordinates D m ell b)).fst = algebraMap A R ((counit (A := A) ((L.geometricDilatationStage D m).carrier)) b)
    rw [DualScalarChange.coefficients]
    rfl
  rw [hc,ht,mul_one]

variable [Algebra ((L.geometricDilatationStage D m).carrier) R] [IsScalarTower A ((L.geometricDilatationStage D m).carrier) R] (S : Submonoid ((L.geometricDilatationStage D m).carrier)) [IsLocalization S R]

/-- The same natural point's deformation extends over the localization;
its denominator units are derived from the whole reduction equation. -/
def integralLocalizedDualCoordinates : R →ₐ[A] DualNumber R :=
  IsLocalization.liftAlgHom (M := S)
    (f := L.integralTranslatedDualCoordinates D m ell R (IsScalarTower.toAlgHom A ((L.geometricDilatationStage D m).carrier) R)) (by
      intro s
      apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      have h := AlgHom.congr_fun
        (L.integralTranslatedDualCoordinates_fst D m ell R (IsScalarTower.toAlgHom A ((L.geometricDilatationStage D m).carrier) R)) (s : ((L.geometricDilatationStage D m).carrier))
      change IsUnit ((L.integralTranslatedDualCoordinates D m ell R
        (IsScalarTower.toAlgHom A ((L.geometricDilatationStage D m).carrier) R) s).fst)
      rw [show (L.integralTranslatedDualCoordinates D m ell R
        (IsScalarTower.toAlgHom A ((L.geometricDilatationStage D m).carrier) R) s).fst = algebraMap ((L.geometricDilatationStage D m).carrier) R s from h]
      exact IsLocalization.map_units R s)

theorem integralLocalizedDualCoordinates_coefficient (b : ((L.geometricDilatationStage D m).carrier)) :
    L.integralLocalizedDualCoordinates D m ell R S (algebraMap ((L.geometricDilatationStage D m).carrier) R b) =
      L.integralTranslatedDualCoordinates D m ell R (IsScalarTower.toAlgHom A ((L.geometricDilatationStage D m).carrier) R) b :=
  IsLocalization.lift_eq _ _

theorem integralLocalizedDualCoordinates_fst :
    (fstHom A R R).comp (L.integralLocalizedDualCoordinates D m ell R S) = AlgHom.id A R := by
  apply IsLocalization.algHom_ext (W := S)
  ext b
  change (L.integralLocalizedDualCoordinates D m ell R S (algebraMap ((L.geometricDilatationStage D m).carrier) R b)).fst = algebraMap ((L.geometricDilatationStage D m).carrier) R b
  rw [L.integralLocalizedDualCoordinates_coefficient D m ell R S]
  exact AlgHom.congr_fun
    (L.integralTranslatedDualCoordinates_fst D m ell R (IsScalarTower.toAlgHom A ((L.geometricDilatationStage D m).carrier) R)) b

/-- The localized coordinate deformation gives its A-derivation. -/
def integralLocalizedTangentDerivation : Derivation A R R where
  toLinearMap := {
    toFun := fun r => (L.integralLocalizedDualCoordinates D m ell R S r).snd
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun a x => by rw [map_smul]; rfl }
  map_one_eq_zero' := by
    change (L.integralLocalizedDualCoordinates D m ell R S 1).snd = 0
    rw [map_one]
    rfl
  leibniz' x y := by
    have hf (r : R) : (L.integralLocalizedDualCoordinates D m ell R S r).fst = r :=
      AlgHom.congr_fun (L.integralLocalizedDualCoordinates_fst D m ell R S) r
    change (L.integralLocalizedDualCoordinates D m ell R S (x*y)).snd =
      x * (L.integralLocalizedDualCoordinates D m ell R S y).snd +
        y * (L.integralLocalizedDualCoordinates D m ell R S x).snd
    rw [map_mul]
    change (L.integralLocalizedDualCoordinates D m ell R S x).fst *
        (L.integralLocalizedDualCoordinates D m ell R S y).snd +
      (L.integralLocalizedDualCoordinates D m ell R S x).snd *
        (L.integralLocalizedDualCoordinates D m ell R S y).fst = _
    rw [hf,hf,mul_comm _ y]

/-- Entrywise D_R(g)=g*X uses the translated point and the same
integral comparison matrix X_ell, not a caller frame or derivative law. -/
theorem integralLocalizedTangentDerivation_matrix :
    (fun i j => L.integralLocalizedTangentDerivation D m ell R S
      (algebraMap ((L.geometricDilatationStage D m).carrier) R ((L.universalPoint D m).matrix i j))) =
    ((L.universalPoint D m).matrix.map (algebraMap ((L.geometricDilatationStage D m).carrier) R)) *
      ((L.identityDualMatrix D m ell).map (algebraMap A R)) := by
  let psi := IsScalarTower.toAlgHom A ((L.geometricDilatationStage D m).carrier) R
  let x := affineMap ((inlAlgHom A R R).comp psi)
  let t := affineMap (DualScalarChange.hom A R) ≫ L.integralTangentDualPoint D m ell
  have hx (b : ((L.geometricDilatationStage D m).carrier)) : coordinates ((L.geometricDilatationStage D m).carrier) x b = inl (algebraMap ((L.geometricDilatationStage D m).carrier) R b) := by
    rw [show x = _ from rfl,coordinates_affineMap]
    rfl
  have ht (b : ((L.geometricDilatationStage D m).carrier)) : coordinates ((L.geometricDilatationStage D m).carrier) t b =
      ⟨algebraMap A R ((counit (A := A) ((L.geometricDilatationStage D m).carrier)) b),algebraMap A R (ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier) (counit (A := A) ((L.geometricDilatationStage D m).carrier)) b))⟩ := by
    rw [show t = _ from rfl,coordinates_comp]
    change (DualScalarChange.hom A R) (coordinates ((L.geometricDilatationStage D m).carrier) (L.integralTangentDualPoint D m ell) b) = _
    rw [show coordinates ((L.geometricDilatationStage D m).carrier) (L.integralTangentDualPoint D m ell) =
      L.integralTangentDualCoordinates D m ell from coordinates_affineMap ((L.geometricDilatationStage D m).carrier) _,DualScalarChange.coefficients]
    rfl
  ext i j
  change (L.integralLocalizedDualCoordinates D m ell R S
    (algebraMap ((L.geometricDilatationStage D m).carrier) R ((L.universalPoint D m).matrix i j))).snd = _
  rw [L.integralLocalizedDualCoordinates_coefficient D m ell R S]
  change (coordinates ((L.geometricDilatationStage D m).carrier) (x*t) ((L.universalPoint D m).matrix i j)).snd = _
  have hp := congrArg TrivSqZeroExt.snd (L.integralMatrix_product_coordinates D m x t i j)
  rw [hp]
  rw [TrivSqZeroExt.snd_sum]
  change (∑ k, (coordinates ((L.geometricDilatationStage D m).carrier) x
      ((L.universalPoint D m).matrix i k) *
    coordinates ((L.geometricDilatationStage D m).carrier) t
      ((L.universalPoint D m).matrix k j)).snd) =
    ∑ k, algebraMap ((L.geometricDilatationStage D m).carrier) R
      ((L.universalPoint D m).matrix i k) *
      algebraMap A R (ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier)
        (counit (A := A) ((L.geometricDilatationStage D m).carrier))
        ((L.universalPoint D m).matrix k j)))
  apply Finset.sum_congr rfl
  intro k hk
  rw [hx,ht]
  change algebraMap ((L.geometricDilatationStage D m).carrier) R
      ((L.universalPoint D m).matrix i k) *
      algebraMap A R (ell (IdentityDifferential.d ((L.geometricDilatationStage D m).carrier)
        (counit (A := A) ((L.geometricDilatationStage D m).carrier))
        ((L.universalPoint D m).matrix k j))) +
    0 * algebraMap A R ((counit (A := A) ((L.geometricDilatationStage D m).carrier))
      ((L.universalPoint D m).matrix k j)) = _
  rw [zero_mul,add_zero]
end LocalDensityMass.BasedLattice
