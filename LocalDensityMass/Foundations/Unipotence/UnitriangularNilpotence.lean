import LocalDensityMass.Foundations.Unipotence.UnitriangularPoints
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.NoncommRing

/-! Uniform nilpotence of the both-array unitriangular point group.
The entry filtration works over ANY receiving commutative ring,including0,
and in dimension0. No point-order or nilpotence certificate is supplied. -/
noncomputable section
open commutatorElement
universe u
namespace LocalDensityMass.Unitriangular
variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}

/-- All coefficients strictly below the specified upper-diagonal shift vanish. -/
def Shift (r : ℕ) (M : Matrix (Fin n) (Fin n) T) : Prop :=
  ∀ i j, j.val < i.val+r → M i j = 0

theorem shift_zero (r : ℕ) : Shift r (0 : Matrix (Fin n) (Fin n) T) := by
  intro i j _
  rfl

theorem shift_add {r : ℕ} {M N : Matrix (Fin n) (Fin n) T}
    (hM : Shift r M) (hN : Shift r N) : Shift r (M+N) := by
  intro i j h
  simp only [Matrix.add_apply,hM i j h,hN i j h,add_zero]

theorem shift_neg {r : ℕ} {M : Matrix (Fin n) (Fin n) T}
    (hM : Shift r M) : Shift r (-M) := by
  intro i j h
  simp only [Matrix.neg_apply,hM i j h,neg_zero]

theorem shift_sub {r : ℕ} {M N : Matrix (Fin n) (Fin n) T}
    (hM : Shift r M) (hN : Shift r N) : Shift r (M-N) := by
  rw [sub_eq_add_neg]
  exact shift_add hM (shift_neg hN)

/-- The whole matrix product adds shifts. -/
theorem shift_mul {r s : ℕ} {M N : Matrix (Fin n) (Fin n) T}
    (hM : Shift r M) (hN : Shift s N) : Shift (r+s) (M*N) := by
  classical
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val < i.val+r
  · rw [hM i t ht,zero_mul]
  · rw [hN t j (by omega),mul_zero]

theorem shift_of_entries {M : Matrix (Fin n) (Fin n) T} (hM : entries M) : Shift 0 M := by
  classical
  intro i j h
  have hj : j < i := by change j.val < i.val; omega
  rw [hM i j hj.le]
  simp [Matrix.one_apply,ne_of_gt hj]

theorem shift_sub_one {M : Matrix (Fin n) (Fin n) T} (hM : entries M) : Shift 1 (M-1) := by
  intro i j h
  have hj : j ≤ i := by change j.val ≤ i.val; omega
  rw [Matrix.sub_apply,hM i j hj,sub_self]

/-- Forward coefficients determine the both-array point. -/
theorem point_eq_one_of_matrix (x : Point A n T) (h : x.val.matrix = 1) : x = 1 := by
  apply Subtype.ext
  apply NaiveOrthogonal.Point.ext
  · exact h
  · have hi := x.val.mul_inverse
    rw [h,Matrix.one_mul] at hi
    exact hi

/-- Whole commutator difference,using both inverse equations. -/
theorem commutator_matrix_sub_one (x y : Point A n T) :
    (⁅x,y⁆).val.matrix-1 =
      ((x.val.matrix-1)*(y.val.matrix-1)-(y.val.matrix-1)*(x.val.matrix-1))*
        x.val.inverse*y.val.inverse := by
  have hd : (x.val.matrix-1)*(y.val.matrix-1)-(y.val.matrix-1)*(x.val.matrix-1) =
      x.val.matrix*y.val.matrix-y.val.matrix*x.val.matrix := by noncomm_ring
  rw [hd,sub_mul,sub_mul]
  have hz : (y.val.matrix*x.val.matrix)*x.val.inverse*y.val.inverse = 1 := by
    rw [Matrix.mul_assoc y.val.matrix x.val.matrix x.val.inverse,
      x.val.mul_inverse,Matrix.mul_one,y.val.mul_inverse]
  rw [hz]
  rfl

/-- A commutator with an arbitrary unitriangular point raises depth by one. -/
theorem shift_commutator {r : ℕ} (x y : Point A n T)
    (hx : Shift r (x.val.matrix-1)) : Shift (r+1) ((⁅x,y⁆).val.matrix-1) := by
  rw [commutator_matrix_sub_one]
  have hxy := shift_mul hx (shift_sub_one y.property.1)
  have hyx : Shift (r+1) ((y.val.matrix-1)*(x.val.matrix-1)) := by
    simpa only [Nat.add_comm] using shift_mul (shift_sub_one y.property.1) hx
  have h := shift_mul (shift_mul (shift_sub hxy hyx) (shift_of_entries x.property.2))
    (shift_of_entries y.property.2)
  simpa only [Nat.add_zero] using h

/-- Descending subgroups,defined by whole coefficients. -/
def depthSubgroup (r : ℕ) : Subgroup (Point A n T) where
  carrier := {x | Shift (r+1) (x.val.matrix-1)}
  one_mem' := by
    change Shift (r+1) (1-1 : Matrix (Fin n) (Fin n) T)
    rw [sub_self]
    exact shift_zero _
  mul_mem' {x y} hx hy := by
    change Shift (r+1) (x.val.matrix*y.val.matrix-1)
    have h : x.val.matrix*y.val.matrix-1 = (x.val.matrix-1)*y.val.matrix+(y.val.matrix-1) := by
      noncomm_ring
    rw [h]
    exact shift_add (by simpa only [Nat.add_zero] using shift_mul hx (shift_of_entries y.property.1)) hy
  inv_mem' {x} hx := by
    change Shift (r+1) (x.val.inverse-1)
    have h : x.val.inverse-1 = -((x.val.matrix-1)*x.val.inverse) := by
      rw [sub_mul,x.val.mul_inverse,one_mul,neg_sub]
    rw [h]
    exact shift_neg (by simpa only [Nat.add_zero] using shift_mul hx (shift_of_entries x.property.2))

theorem depthSubgroup_zero : depthSubgroup (A := A) (T := T) (n := n) 0 = ⊤ := by
  apply top_unique
  intro x _
  exact shift_sub_one x.property.1

/-- Literal finite dimension kills the entire last subgroup,including n=0. -/
theorem depthSubgroup_dim : depthSubgroup (A := A) (T := T) (n := n) n = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply point_eq_one_of_matrix x
  apply sub_eq_zero.mp
  ext i j
  exact hx i j (by have hj := j.isLt; omega)

theorem depthSubgroup_centralSeries :
    Subgroup.IsDescendingCentralSeries (depthSubgroup (A := A) (T := T) (n := n)) := by
  refine ⟨depthSubgroup_zero,?_⟩
  intro x r hx y
  exact shift_commutator x y hx

/-- The same finite bound holds for every receiving algebra. -/
theorem point_lowerCentralSeries_dim :
    (⊤ : Subgroup (Point A n T)).lowerCentralSeries n = ⊥ := by
  apply le_antisymm ?_ bot_le
  rw [← depthSubgroup_dim (A := A) (T := T) (n := n)]
  exact Subgroup.descending_central_series_ge_lower _ depthSubgroup_centralSeries n

theorem point_isNilpotent : Group.IsNilpotent (Point A n T) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n,point_lowerCentralSeries_dim⟩

/-- A faithful point hom inherits the same bound, not a supplied nilpotence premise. -/
theorem faithful_lowerCentralSeries_dim {G : Type u} [Group G]
    (f : G →* Point A n T) (hf : Function.Injective f) :
    (⊤ : Subgroup G).lowerCentralSeries n = ⊥ := by
  let H : ℕ → Subgroup G := fun r => (depthSubgroup (A := A) (T := T) (n := n) r).comap f
  have hH : Subgroup.IsDescendingCentralSeries H := by
    refine ⟨?_,?_⟩
    · change (depthSubgroup (A := A) (T := T) (n := n) 0).comap f = ⊤
      rw [depthSubgroup_zero,Subgroup.comap_top]
    · intro x r hx y
      change Shift ((r+1)+1) (((f ⁅x,y⁆).val).matrix-1)
      have hm : f ⁅x,y⁆ = ⁅f x,f y⁆ := by simp only [commutatorElement_def,map_mul,map_inv]
      rw [hm]
      exact shift_commutator (f x) (f y) hx
  have hn : H n = ⊥ := by
    change (depthSubgroup (A := A) (T := T) (n := n) n).comap f = ⊥
    rw [depthSubgroup_dim,MonoidHom.comap_bot]
    apply le_antisymm ?_ bot_le
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply hf
    exact (show f x = 1 from hx).trans (map_one f).symm
  apply le_antisymm ?_ bot_le
  rw [← hn]
  exact Subgroup.descending_central_series_ge_lower H hH n
end LocalDensityMass.Unitriangular
