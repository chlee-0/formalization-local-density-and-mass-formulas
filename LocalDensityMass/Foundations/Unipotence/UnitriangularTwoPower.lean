import LocalDensityMass.Foundations.Unipotence.UnitriangularEmbeddingCriterionBasic
import LocalDensityMass.Foundations.Representations.CharacteristicTwoUnipotence
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! Literal unitriangular entries give a uniform characteristic-two exponent
on ALL algebra/scheme tests, including zero rings and dimension zero. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular
variable {A T : Type u} [CommRing A] [CharP A 2] [CommRing T] [Algebra A T] {n : ℕ}

/-- A power of the strictly upper part has no entries below its literal shift. -/
theorem sub_one_power_entry (M : Matrix (Fin n) (Fin n) T) (hM : entries M)
    (r : ℕ) (i j : Fin n) (h : j.val < i.val+r) : ((M-1)^r) i j = 0 := by
  classical
  induction r generalizing i j with
  | zero =>
    have hij : i ≠ j := by intro he; subst j; omega
    simp [hij]
  | succ r hr =>
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t.val < i.val+r
    · rw [hr i t ht,zero_mul]
    · have hjt : j ≤ t := by change j.val ≤ t.val; omega
      have hz : (M-1) t j = 0 := by rw [Matrix.sub_apply,hM t j hjt,sub_self]
      rw [hz,mul_zero]

theorem dimension_le_two_power (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n hn =>
    have hp : 0 < 2^n := pow_pos (by decide) _
    rw [pow_succ]
    omega

include A in
/-- The same explicit exponent works for the entire matrix, in every receiving algebra. -/
theorem matrix_power_two_dim (M : Matrix (Fin n) (Fin n) T) (hM : entries M) : M^(2^n) = 1 := by
  have hz : (M-1)^(2^n) = 0 := by
    ext i j
    apply sub_one_power_entry M hM
    have hj := j.isLt
    have hn := dimension_le_two_power n
    omega
  exact sub_eq_zero.mp ((CharacteristicTwoUnipotence.sub_one_pow (k := A) M n).symm.trans hz)

def matrixHom : Point A n T →* Matrix (Fin n) (Fin n) T where
  toFun x := x.val.matrix
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Both inverse arrays give the exact group power equation, even
for empty matrices or a zero receiving algebra. -/
theorem point_power_two_dim (x : Point A n T) : x^(2^n) = 1 := by
  have hM : (x^(2^n)).val.matrix = 1 := by
    change matrixHom (x^(2^n)) = 1
    rw [map_pow]
    exact matrix_power_two_dim (A := A) x.val.matrix x.property.1
  apply Subtype.ext
  refine NaiveOrthogonal.Point.ext (H := (0 : Matrix (Fin n) (Fin n) A)) (T := T)
    (x := (x^(2^n)).val) (y := (1 : Point A n T).val) ?_ ?_
  · exact hM
  · have h := (x^(2^n)).val.mul_inverse
    rw [hM,Matrix.one_mul] at h
    exact h

attribute [local instance] Over.cartesianMonoidalCategory
variable (A) (n)
local instance twoPowerTargetGroup : GrpObj (object A n) := groupObject A n

/-- Every scheme test point group of the unitriangular scheme is a
two-group; its global ring is not assumed reduced/finite-type/nonzero. -/
theorem schemePoints_isTwoGroup (X : Over (NaiveOrthogonal.Base (A := A))) :
    IsPGroup 2 (X ⟶ object A n) := by
  intro p
  refine ⟨n,?_⟩
  let e := schemePointsMulEquiv A n X
  apply e.injective
  rw [map_pow,map_one]
  exact point_power_two_dim (e p)

end LocalDensityMass.Unitriangular

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]

/-- A base-field closed unitriangular group embedding derives
two-group point groups on all schemes. No point-order certificate. -/
theorem points_isTwoGroup_of_unitriangular (hE : Unitriangular.HasClosedGroupEmbedding E)
    (X : Over (NaiveOrthogonal.Base (A := k))) : IsPGroup 2 (X ⟶ E) := by
  obtain ⟨N,f,hf,hg⟩ := hE
  letI := Unitriangular.groupObject k N
  letI := hg
  letI := hf
  letI : Mono f := Over.mono_of_mono_left _
  exact (Unitriangular.schemePoints_isTwoGroup k N X).of_injective (GroupSchemeKernel.pointHom f X)
    (fun _ _ h => (cancel_mono f).mp h)
end LocalDensityMass.SchemeLinear
