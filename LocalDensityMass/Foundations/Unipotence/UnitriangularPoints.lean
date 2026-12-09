import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! Upper-unitriangular groups retain both inverse arrays over every
commutative ring, including zero rings and zero matrix dimension. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular
variable {A : Type u} [CommRing A] {n : ℕ}

/-- All diagonal entries are one and all entries below them are zero. -/
def entries {T : Type u} [CommRing T] (M : Matrix (Fin n) (Fin n) T) : Prop :=
  ∀ i j : Fin n, j ≤ i → M i j = (1 : Matrix (Fin n) (Fin n) T) i j

theorem entries_one {T : Type u} [CommRing T] : entries (1 : Matrix (Fin n) (Fin n) T) :=
  fun _ _ _ => rfl

theorem entries_mul {T : Type u} [CommRing T] {M N : Matrix (Fin n) (Fin n) T}
    (hM : entries M) (hN : entries N) : entries (M*N) := by
  classical
  intro i j hji
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [hM i i le_rfl,hN i j hji]
    simp
  · intro r _ hri
    by_cases hle : r ≤ i
    · rw [hM i r hle]
      simp [Ne.symm hri]
    · have hjr : j < r := lt_of_le_of_lt hji (lt_of_not_ge hle)
      rw [hN r j hjr.le]
      simp [ne_of_gt hjr]
  · simp

theorem entries_map {T S : Type u} [CommRing T] [CommRing S]
    (f : T →+* S) {M : Matrix (Fin n) (Fin n) T} (hM : entries M) : entries (M.map f) := by
  classical
  intro i j hji
  change f (M i j) = _
  rw [hM i j hji]
  by_cases hij : i = j <;> simp [Matrix.one_apply,hij]

/-- The GL subgroup with both arrays constrained, not just field points. -/
def subgroup (T : Type u) [CommRing T] [Algebra A T] :
    Subgroup (NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T) where
  carrier := {x | entries x.matrix ∧ entries x.inverse}
  one_mem' := ⟨entries_one,entries_one⟩
  mul_mem' hx hy := ⟨entries_mul hx.1 hy.1,entries_mul hy.2 hx.2⟩
  inv_mem' hx := ⟨hx.2,hx.1⟩

abbrev Point (A : Type u) [CommRing A] (n : ℕ) (T : Type u) [CommRing T] [Algebra A T] :=
  subgroup (A := A) (n := n) T

/-- Every coefficient map preserves both full arrays and every group operation. -/
def pointMap {T S : Type u} [CommRing T] [Algebra A T] [CommRing S] [Algebra A S]
    (f : T →ₐ[A] S) : Point A n T →* Point A n S where
  toFun x := ⟨x.val.map 0 f,entries_map f.toRingHom x.property.1,entries_map f.toRingHom x.property.2⟩
  map_one' := Subtype.ext ((NaiveOrthogonal.Point.mapHom 0 f).map_one)
  map_mul' x y := Subtype.ext ((NaiveOrthogonal.Point.mapHom 0 f).map_mul x.val y.val)
end LocalDensityMass.Unitriangular
