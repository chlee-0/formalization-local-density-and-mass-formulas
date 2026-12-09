import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

/-! Push the whole kernel-pair difference along a kernel
character. The kernel may be nonreduced. No Ga kernel,section or cocycle is
received as a certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.KernelCharacterDifference
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance characterGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {N E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (n : N ⟶ E) [IsMonHom n]
  (hk : IsPullback n (toUnit _) f η[H])

include hk in
theorem kernel_identity : n ≫ f = 1 := by rw [hk.w,Hom.one_def]

def difference {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : X ⟶ N :=
  hk.lift (p⁻¹*q) (toUnit X) (by
    rw [MonObj.mul_comp,GrpObj.inv_comp,h,inv_mul_cancel,Hom.one_def])

theorem difference_inclusion {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : difference f n hk p q h ≫ n = p⁻¹*q := hk.lift_fst _ _ _

theorem difference_unique {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) (a : X ⟶ N) (ha : a ≫ n = p⁻¹*q) :
    a = difference f n hk p q h := by
  apply hk.hom_ext
  · rw [difference_inclusion,ha]
  · exact Subsingleton.elim _ _

theorem difference_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (a : Y ⟶ X) (p q : X ⟶ E) (h : p ≫ f = q ≫ f) :
    a ≫ difference f n hk p q h = difference f n hk (a ≫ p) (a ≫ q)
      (by simpa only [Category.assoc] using congrArg (fun t => a ≫ t) h) := by
  apply difference_unique
  rw [Category.assoc,difference_inclusion,MonObj.comp_mul,GrpObj.comp_inv]

theorem difference_self {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    difference f n hk p p rfl = 1 := by
  symm
  apply difference_unique
  rw [MonObj.one_comp,inv_mul_cancel]

theorem difference_cocycle {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q r : X ⟶ E) (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    difference f n hk p q hpq * difference f n hk q r hqr = difference f n hk p r (hpq.trans hqr) := by
  apply difference_unique
  rw [MonObj.mul_comp,difference_inclusion,difference_inclusion]
  group

variable (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]

def character {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : X ⟶ AdditiveGroupScheme.object k :=
  difference f n hk p q h ≫ φ

theorem character_cocycle {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q r : X ⟶ E) (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    character f n hk φ p q hpq * character f n hk φ q r hqr =
      character f n hk φ p r (hpq.trans hqr) := by
  rw [character,character,← MonObj.mul_comp,difference_cocycle]
  rfl

theorem character_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (a : Y ⟶ X) (p q : X ⟶ E) (h : p ≫ f = q ≫ f) :
    a ≫ character f n hk φ p q h = character f n hk φ (a ≫ p) (a ≫ q)
      (by simpa only [Category.assoc] using congrArg (fun t => a ≫ t) h) := by
  rw [character,← Category.assoc,difference_comp]
  rfl

theorem character_self {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    character f n hk φ p p rfl = 1 := by rw [character,difference_self,MonObj.one_comp]

def value {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : NaiveOrthogonal.globalRing X :=
  (AdditiveGroupScheme.schemePointsMulEquiv k X (character f n hk φ p q h)).toAdd

theorem value_cocycle {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q r : X ⟶ E) (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    value f n hk φ p q hpq + value f n hk φ q r hqr = value f n hk φ p r (hpq.trans hqr) := by
  unfold value
  rw [← AdditiveGroupScheme.schemePoints_mul,character_cocycle]

variable {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
open AffineEtaleReduction

def scalarValue (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) : T :=
  coordinates (AdditiveGroupScheme.Ring k) (character f n hk φ p q h) (AdditiveGroupScheme.coordinate k)

theorem scalar_global (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) :
    value f n hk φ p q h = (NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _))
      (scalarValue f n hk φ p q h) := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) _
    (character f n hk φ p q h)) (AdditiveGroupScheme.coordinate k) = _
  rw [← affineMap_coordinates (AdditiveGroupScheme.Ring k) (character f n hk φ p q h),
    AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap]
  rfl

theorem scalar_cocycle (p q r : affine (A := k) T ⟶ E)
    (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    scalarValue f n hk φ p q hpq + scalarValue f n hk φ q r hqr =
      scalarValue f n hk φ p r (hpq.trans hqr) := by
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  rw [map_add,← scalar_global,← scalar_global,← scalar_global]
  exact value_cocycle f n hk φ p q r hpq hqr

theorem scalar_comp (θ : T →ₐ[k] U) (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) :
    θ (scalarValue f n hk φ p q h) = scalarValue f n hk φ (affineMap θ ≫ p) (affineMap θ ≫ q)
      (by simpa only [Category.assoc] using congrArg (fun t => affineMap θ ≫ t) h) := by
  unfold scalarValue
  rw [← character_comp,coordinates_comp]
  rfl
end LocalDensityMass.KernelCharacterDifference
