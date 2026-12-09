import LocalDensityMass.Foundations.Unipotence.UnitriangularEmbeddingCriterionBasic
import LocalDensityMass.Foundations.Unipotence.UnitriangularNilpotence

/-! A common power exponent from the same whole unitriangular coefficient shifts.
The receiving hypothesis is 2=0, which retains the zero ring. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular
variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}

/-- Squaring doubles coefficient depth in every ring with 2=0. -/
theorem shift_square (h2 : (2 : T) = 0) {r : ℕ} (x : Point A n T)
    (hx : Shift r (x.val.matrix-1)) : Shift (r+r) ((x^2).val.matrix-1) := by
  have hd : (x.val.matrix-1)+(x.val.matrix-1) = 0 := by
    ext i j
    change (x.val.matrix-1) i j + (x.val.matrix-1) i j = 0
    rw [← two_mul,h2,zero_mul]
  have hs : x.val.matrix*x.val.matrix-1 =
      (x.val.matrix-1)*(x.val.matrix-1)+((x.val.matrix-1)+(x.val.matrix-1)) := by
    noncomm_ring
  rw [pow_two]
  change Shift (r+r) (x.val.matrix*x.val.matrix-1)
  rw [hs,hd,add_zero]
  exact shift_mul hx hx

theorem point_twoPower_shift (h2 : (2 : T) = 0) (r : ℕ) (x : Point A n T) :
    Shift (2^r) ((x^(2^r)).val.matrix-1) := by
  induction r with
  | zero => simpa only [pow_zero,pow_one] using shift_sub_one x.property.1
  | succ r hr =>
    rw [Nat.pow_succ,pow_mul]
    simpa only [Nat.mul_two] using shift_square h2 (x^(2^r)) hr

/-- Finite matrix size gives ONE exponent; n=0 and the zero receiving ring remain. -/
theorem point_twoPower_dim (h2 : (2 : T) = 0) (x : Point A n T) : x^(2^n) = 1 := by
  apply point_eq_one_of_matrix
  apply sub_eq_zero.mp
  ext i j
  apply point_twoPower_shift h2 n x i j
  have hj := j.isLt
  have hn : ∀ r : ℕ, r ≤ 2^r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.pow_succ]
      have hp : 0 < 2^r := pow_pos (by decide) r
      omega
  have hsize := hn n
  omega

attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] (N : ℕ)
local instance powerEmbeddingTarget : GrpObj (object k N) := groupObject k N

/-- Whole represented coordinates and closed group injection transfer
the same exponent to every scheme test, with no receiving characteristic instance. -/
theorem embedding_twoPower (f : E ⟶ object k N) [IsMonHom f]
    [IsClosedImmersion f.left] (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    p^(2^N) = 1 := by
  let e := schemePointsMulEquiv k N X
  let g := e.toMonoidHom.comp (embeddingTestPoints E N f X)
  apply (e.injective.comp (embeddingTestPoints_injective E N f X))
  change g (p^(2^N)) = g 1
  rw [map_pow,map_one]
  have h2 : (2 : NaiveOrthogonal.globalRing X) = 0 := by
    have hk : (2 : k) = 0 := CharP.cast_eq_zero k 2
    simpa only [map_ofNat,map_zero] using
      congrArg (algebraMap k (NaiveOrthogonal.globalRing X)) hk
  exact point_twoPower_dim h2 (g p)

end LocalDensityMass.Unitriangular
