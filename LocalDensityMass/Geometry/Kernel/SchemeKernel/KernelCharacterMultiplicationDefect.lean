import LocalDensityMass.Foundations.Unipotence.GaGraphQuotientScheme
import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCharacterDifference

/-! The regular coordinate's multiplication defect. The whole defect
is invariant under both independent kernel translations. This is descent
input, not a supplied descended two-cocycle or bottom group law. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.KernelCharacterMultiplicationDefect
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance defectGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {N E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj E] [IsCommMonObj E]
  (t : E ⟶ AdditiveGroupScheme.object k) (n : N ⟶ E) [IsMonHom n]
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]
  (ha : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) (a : X ⟶ N),
    (p*(a ≫ n)) ≫ t = (p ≫ t)*(a ≫ φ))

/-- Positive multiplication defect t(pq)-t(p)-t(q),written in Ga's group. -/
def point {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E) :
    X ⟶ AdditiveGroupScheme.object k := ((p*q) ≫ t)*((p ≫ t)*(q ≫ t))⁻¹

def map : E ⊗ E ⟶ AdditiveGroupScheme.object k := point t (fst _ _) (snd _ _)

theorem map_points {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E) :
    lift p q ≫ map t = point t p q := by
  simp only [map,point,MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,lift_fst,lift_snd]

theorem point_comp {X Y : Over (NaiveOrthogonal.Base (A := k))} (a : Y ⟶ X) (p q : X ⟶ E) :
    a ≫ point t p q = point t (a ≫ p) (a ≫ q) := by
  simp only [point,MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc]

theorem point_symm {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E) :
    point t p q = point t q p := by
  rw [point,point,mul_comm p q,GaGraphPushout.point_comm X (p ≫ t) (q ≫ t)]

/-- A scalar identity on every scheme keeps all nilpotents. -/
theorem point_value {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (point t p q)).toAdd =
      (AdditiveGroupScheme.schemePointsMulEquiv k X ((p*q) ≫ t)).toAdd -
        (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ t)).toAdd -
        (AdditiveGroupScheme.schemePointsMulEquiv k X (q ≫ t)).toAdd := by
  simp only [point,AdditiveGroupScheme.schemePoints_mul,AdditiveGroupScheme.schemePoints_inv]
  abel

include ha in
/-- Commutativity and both translation equations prove entire invariance. -/
theorem point_translate {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (a b : X ⟶ N) :
    point t (p*(a ≫ n)) (q*(b ≫ n)) = point t p q := by
  have he : (p*(a ≫ n))*(q*(b ≫ n)) = (p*q)*((a*b) ≫ n) := by
    rw [MonObj.mul_comp]
    exact mul_mul_mul_comm _ _ _ _
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  have hφ : (a*b) ≫ φ = (a ≫ φ)*(b ≫ φ) := by rw [MonObj.mul_comp]
  rw [point_value,point_value,he,ha X (p*q) (a*b),ha X p a,ha X q b,hφ]
  simp only [AdditiveGroupScheme.schemePoints_mul]
  abel

variable (ht : η[E] ≫ t = η[AdditiveGroupScheme.object k])
include ht in
theorem point_one_left {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    point t 1 p = 1 := by
  rw [point,one_mul,GaGraphQuotientScheme.coordinate_one t ht X,one_mul,mul_inv_cancel]

include ht in
theorem point_one_right {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    point t p 1 = 1 := by rw [point_symm,point_one_left t ht]

/-- Associativity gives the whole Hochschild identity before any descent. -/
theorem point_cocycle {X : Over (NaiveOrthogonal.Base (A := k))} (p q r : X ⟶ E) :
    point t p q * point t (p*q) r = point t q r * point t p (q*r) := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  simp only [AdditiveGroupScheme.schemePoints_mul,point_value,mul_assoc]
  abel

variable {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (hk : IsPullback n (toUnit _) f η[H])
include hk ha in
/-- Entire kernel-pair invariance is derived, not given as a descent certificate. -/
theorem point_equal_fibres {X : Over (NaiveOrthogonal.Base (A := k))}
    (p p' q q' : X ⟶ E) (hp : p ≫ f = p' ≫ f) (hq : q ≫ f = q' ≫ f) :
    point t p q = point t p' q' := by
  let a := KernelCharacterDifference.difference f n hk p p' hp
  let b := KernelCharacterDifference.difference f n hk q q' hq
  have ha' : p*(a ≫ n) = p' := by
    rw [KernelCharacterDifference.difference_inclusion,mul_inv_cancel_left]
  have hb' : q*(b ≫ n) = q' := by
    rw [KernelCharacterDifference.difference_inclusion,mul_inv_cancel_left]
  rw [← ha',← hb',point_translate t n φ ha]
end LocalDensityMass.KernelCharacterMultiplicationDefect
