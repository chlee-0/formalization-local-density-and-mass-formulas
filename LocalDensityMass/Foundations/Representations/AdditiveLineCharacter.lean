import LocalDensityMass.Foundations.Unipotence.UnitriangularGLObject
import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme
import Mathlib.Tactic.Ring

/-! Every one-dimensional group representation of Ga in characteristic
 two is trivial. The whole polynomial coordinate ring is reduced. No assertion
 about a possibly nonreduced receiving algebra is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AdditiveLineCharacter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2]
local instance gaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance glGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0

/-- This is an entire ALL-scheme group equation, including nonreduced tests. -/
theorem square_one (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ AdditiveGroupScheme.object k) : p*p=1 := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  rw [AdditiveGroupScheme.schemePoints_mul,AdditiveGroupScheme.schemePoints_one]
  have htwo : (2 : NaiveOrthogonal.globalRing X) = 0 := by
    have hk : (1 : k)+1 = 0 := by
      simpa only [Nat.cast_ofNat,one_add_one_eq_two] using (CharP.cast_eq_zero k 2)
    have h := congrArg (algebraMap k (NaiveOrthogonal.globalRing X)) hk
    have he : (1 : NaiveOrthogonal.globalRing X)+1 = 0 := by
      simpa only [map_add,map_one,map_zero] using h
    exact (show (2 : NaiveOrthogonal.globalRing X) = 1+1 by ring).trans he
  calc
    _ = (2 : NaiveOrthogonal.globalRing X) *
        (AdditiveGroupScheme.schemePointsMulEquiv k X p).toAdd := by ring
    _ = 0 := by rw [htwo,zero_mul]

/-- Reducedness is used only for the Ga coordinate ring. The universal group point then detects the whole morphism, not just field points. -/
theorem trivial (r : AdditiveGroupScheme.object k ⟶ Unitriangular.glObject k 1) [IsMonHom r] : r=1 := by
  let X := AdditiveGroupScheme.object k
  let R := NaiveOrthogonal.globalRing X
  letI : _root_.IsReduced R := by
    change _root_.IsReduced (NaiveOrthogonal.globalRing
      (NaiveOrthogonal.affineTest (A := k) (AdditiveGroupScheme.Ring k)))
    exact isReduced_of_injective
      (NaiveOrthogonal.affineGlobalEquiv (A := k) (AdditiveGroupScheme.Ring k))
      (NaiveOrthogonal.affineGlobalEquiv (A := k) (AdditiveGroupScheme.Ring k)).injective
  let a := NaiveOrthogonal.schemePointsMulEquiv (0 : Matrix (Fin 1) (Fin 1) k) X r
  have ha : a*a=1 := by
    rw [← map_mul]
    have h : r*r=1 := by
      have h := MonObj.mul_comp (𝟙 X) (𝟙 X) r
      have he := congrArg (fun z : X ⟶ AdditiveGroupScheme.object k => z ≫ r)
        (square_one X (𝟙 X))
      have hm : r*r = (𝟙 X * 𝟙 X) ≫ r := by
        simpa only [Category.id_comp] using h.symm
      exact hm.trans (he.trans (MonObj.one_comp r))
    rw [h,map_one]
  have hs : a.matrix 0 0 * a.matrix 0 0 = 1 := by
    have h := congrArg (fun z : NaiveOrthogonal.Point (0 : Matrix (Fin 1) (Fin 1) k) R => z.matrix 0 0) ha
    simpa [NaiveOrthogonal.Point.mul_matrix,Matrix.mul_apply] using h
  have hz : (a.matrix 0 0 - 1)^2=0 := by
    calc
      _ = a.matrix 0 0 * a.matrix 0 0 - 1 := by
        have htwo : (2 : R)=0 := by
          have hk : (1 : k)+1 = 0 := by
            simpa only [Nat.cast_ofNat,one_add_one_eq_two] using (CharP.cast_eq_zero k 2)
          have h := congrArg (algebraMap k R) hk
          have he : (1 : R)+1 = 0 := by simpa only [map_add,map_one,map_zero] using h
          exact (show (2 : R) = 1+1 by ring).trans he
        have hneg : (1 : R) = -1 := by
          have he : (1 : R)+1 = (-1)+1 := by
            calc
              _ = (2 : R) := by ring
              _ = 0 := htwo
              _ = _ := (neg_add_cancel (1 : R)).symm
          exact add_right_cancel he
        ring_nf
        simp [htwo]
        exact hneg
      _ = 0 := sub_eq_zero.mpr hs
  have hzero : a.matrix 0 0 - 1=0 := IsNilpotent.eq_zero ⟨2,hz⟩
  have hmat : a.matrix=1 := by
    ext i j
    have h := sub_eq_zero.mp hzero
    simpa only [Subsingleton.elim i (0 : Fin 1),Subsingleton.elim j (0 : Fin 1),Matrix.one_apply,ite_true] using h
  apply (NaiveOrthogonal.schemePointsMulEquiv (0 : Matrix (Fin 1) (Fin 1) k) X).injective
  rw [map_one]
  change a=1
  apply NaiveOrthogonal.Point.ext
  · exact hmat
  · have h := a.mul_inverse
    rw [hmat,one_mul] at h
    exact h
end LocalDensityMass.AdditiveLineCharacter
