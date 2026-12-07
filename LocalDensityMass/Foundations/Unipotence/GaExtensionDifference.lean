import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Tactic.Group

/-! The difference of a Ga-kernel extension,from its whole unit
pullback. No torsor/trivialization/difference/cocycle certificate is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GaExtensionDifference
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (i : AdditiveGroupScheme.object k ⟶ E) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[H])

include hk in
theorem kernel_identity : i ≫ f = 1 := by
  rw [hk.w,Hom.one_def]

/-- The group law gives the kernel-valued right difference. -/
theorem difference_identity {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : (p⁻¹ * q) ≫ f = 1 := by
  rw [MonObj.mul_comp,GrpObj.inv_comp,h,inv_mul_cancel]

def difference {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : X ⟶ AdditiveGroupScheme.object k :=
  hk.lift (p⁻¹ * q) (toUnit X) (by rw [difference_identity f p q h,Hom.one_def])

theorem difference_inclusion {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : difference f i hk p q h ≫ i = p⁻¹ * q :=
  hk.lift_fst _ _ _

theorem difference_unique {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) (a : X ⟶ AdditiveGroupScheme.object k)
    (ha : a ≫ i = p⁻¹ * q) : a = difference f i hk p q h := by
  apply hk.hom_ext
  · rw [difference_inclusion,ha]
  · exact Subsingleton.elim _ _

theorem difference_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (a : Y ⟶ X) (p q : X ⟶ E) (h : p ≫ f = q ≫ f) :
    a ≫ difference f i hk p q h = difference f i hk (a ≫ p) (a ≫ q)
      (by simpa only [Category.assoc] using congrArg (fun t => a ≫ t) h) := by
  apply difference_unique
  rw [Category.assoc,difference_inclusion,MonObj.comp_mul,GrpObj.comp_inv]

theorem difference_self {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    difference f i hk p p rfl = 1 := by
  symm
  apply difference_unique
  rw [MonObj.one_comp,inv_mul_cancel]

/-- All THREE test points give the entire additive torsor cocycle. -/
theorem difference_cocycle {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q r : X ⟶ E) (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    difference f i hk p q hpq * difference f i hk q r hqr =
      difference f i hk p r (hpq.trans hqr) := by
  apply difference_unique
  rw [MonObj.mul_comp,difference_inclusion,difference_inclusion]
  group

def value {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E) (h : p ≫ f = q ≫ f) : NaiveOrthogonal.globalRing X :=
  (AdditiveGroupScheme.schemePointsMulEquiv k X (difference f i hk p q h)).toAdd

theorem value_cocycle {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q r : X ⟶ E) (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    value f i hk p q hpq + value f i hk q r hqr = value f i hk p r (hpq.trans hqr) := by
  unfold value
  rw [← AdditiveGroupScheme.schemePoints_mul, difference_cocycle]

theorem value_self {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    value f i hk p p rfl = 0 := by
  rw [value,difference_self,AdditiveGroupScheme.schemePoints_one]

theorem value_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (a : Y ⟶ X) (p q : X ⟶ E) (h : p ≫ f = q ≫ f) :
    NaiveOrthogonal.globalPullback a (value f i hk p q h) =
      value f i hk (a ≫ p) (a ≫ q)
        (by simpa only [Category.assoc] using congrArg (fun t => a ≫ t) h) := by
  have hn := AdditiveGroupScheme.schemePoints_comp k a (difference f i hk p q h)
  have h := congrArg Multiplicative.toAdd hn
  change (AdditiveGroupScheme.schemePointsMulEquiv k Y
    (a ≫ difference f i hk p q _)).toAdd =
      NaiveOrthogonal.globalPullback a
        ((AdditiveGroupScheme.schemePointsMulEquiv k X (difference f i hk p q _)).toAdd) at h
  simpa only [difference_comp,value] using h.symm

/-- The action comes from the inclusion and multiplication. -/
def action : E ⊗ AdditiveGroupScheme.object k ⟶ E := fst _ _ * (snd _ _ ≫ i)

def toPair : E ⊗ AdditiveGroupScheme.object k ⟶ pullback f f :=
  pullback.lift (fst _ _) (action i) (by
    rw [action,MonObj.mul_comp,Category.assoc,kernel_identity f i hk,MonObj.comp_one,mul_one])

theorem toPair_fst : toPair f i hk ≫ pullback.fst f f = fst _ _ := pullback.lift_fst _ _ _
theorem toPair_snd : toPair f i hk ≫ pullback.snd f f = action i := pullback.lift_snd _ _ _

def fromPair : pullback f f ⟶ E ⊗ AdditiveGroupScheme.object k :=
  lift (pullback.fst f f) (difference f i hk (pullback.fst f f) (pullback.snd f f) pullback.condition)

theorem fromPair_fst : fromPair f i hk ≫ fst _ _ = pullback.fst f f := lift_fst _ _
theorem fromPair_snd : fromPair f i hk ≫ snd _ _ =
    difference f i hk (pullback.fst f f) (pullback.snd f f) pullback.condition := lift_snd _ _

/-- Torsor canonical isomorphism. No supplied action isomorphism or section. -/
def canonicalIso : E ⊗ AdditiveGroupScheme.object k ≅ pullback f f where
  hom := toPair f i hk
  inv := fromPair f i hk
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,fromPair_fst,toPair_fst,Category.id_comp]
    · apply hk.hom_ext
      · simp only [Category.id_comp,Category.assoc]
        rw [← Category.assoc (fromPair f i hk) (snd _ _) i,fromPair_snd,
          difference_inclusion,MonObj.comp_mul,GrpObj.comp_inv,toPair_fst,toPair_snd,action]
        exact inv_mul_cancel_left _ _
      · exact Subsingleton.elim _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,toPair_fst,fromPair_fst,Category.id_comp]
    · rw [Category.assoc,toPair_snd,action,MonObj.comp_mul,fromPair_fst,
        ← Category.assoc,fromPair_snd,difference_inclusion,Category.id_comp]
      exact mul_inv_cancel_left _ _

end LocalDensityMass.GaExtensionDifference
