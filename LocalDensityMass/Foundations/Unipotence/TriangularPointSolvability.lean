import LocalDensityMass.Foundations.Unipotence.UnitriangularNilpotence
import LocalDensityMass.Geometry.Kernel.SchemeKernel.SolvableRepresentationKernel
import LocalDensityMass.Lattice.CoordinateBasisConjugation

/-! The both-array upper triangular GL subgroup over ANY scalar
ring is solvable. Its diagonal kernel embeds in the existing unitriangular
group. Dimension zero and zero scalar rings require no separate premise. -/
noncomputable section
universe u
namespace LocalDensityMass.TriangularPoints
variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}

def upper (M : Matrix (Fin n) (Fin n) T) : Prop := ∀ i j, j < i → M i j = 0

theorem upper_one : upper (1 : Matrix (Fin n) (Fin n) T) := by
  intro i j hji
  simp [Matrix.one_apply,ne_of_gt hji]

theorem upper_mul {M N : Matrix (Fin n) (Fin n) T}
    (hM : upper M) (hN : upper N) : upper (M*N) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hri : r < i
  · rw [hM i r hri,zero_mul]
  · rw [hN r j (lt_of_lt_of_le hji (le_of_not_gt hri)),mul_zero]

theorem diagonal_mul {M N : Matrix (Fin n) (Fin n) T}
    (hM : upper M) (hN : upper N) (i : Fin n) :
    (M*N) i i = M i i * N i i := by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro r _ hri
    by_cases hlt : r < i
    · rw [hM i r hlt,zero_mul]
    · rw [hN r i (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hri)),mul_zero]
  · simp

/-- Subgroup of represented GL points, retaining both full arrays. -/
def subgroup (A : Type u) [CommRing A] (n : ℕ) (T : Type u) [CommRing T] [Algebra A T] :
    Subgroup (NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T) where
  carrier := {x | upper x.matrix ∧ upper x.inverse}
  one_mem' := ⟨upper_one,upper_one⟩
  mul_mem' hx hy := ⟨upper_mul hx.1 hy.1,upper_mul hy.2 hx.2⟩
  inv_mem' hx := ⟨hx.2,hx.1⟩

abbrev Point (A : Type u) [CommRing A] (n : ℕ) (T : Type u) [CommRing T] [Algebra A T] :=
  subgroup A n T

/-- Diagonal unit uses the old inverse array, over every scalar ring. -/
def diagonalUnit (p : Point A n T) (i : Fin n) : Tˣ where
  val := p.val.matrix i i
  inv := p.val.inverse i i
  val_inv := by
    rw [← diagonal_mul p.property.1 p.property.2,p.val.mul_inverse]
    simp
  inv_val := by
    rw [← diagonal_mul p.property.2 p.property.1,p.val.inverse_mul]
    simp

def diagonal : Point A n T →* (Fin n → Tˣ) where
  toFun p := diagonalUnit p
  map_one' := by
    funext i
    apply Units.ext
    change (1 : Matrix (Fin n) (Fin n) T) i i = 1
    simp
  map_mul' p q := by
    funext i
    apply Units.ext
    exact diagonal_mul p.property.1 q.property.1 i

theorem unitriangular_entries {M : Matrix (Fin n) (Fin n) T}
    (hM : upper M) (hd : ∀ i, M i i = 1) : Unitriangular.entries M := by
  classical
  intro i j hji
  obtain hlt | rfl := lt_or_eq_of_le hji
  · rw [hM i j hlt]
    simp [Matrix.one_apply,ne_of_gt hlt]
  · simpa using hd j

/-- The entire diagonal kernel embeds in the existing both-array
unitriangular subgroup, with no new nilpotence certificate. -/
def kernelToUnitriangular : (diagonal (A := A) (n := n) (T := T)).ker →*
    Unitriangular.Point A n T where
  toFun p := ⟨p.val.val,
    unitriangular_entries p.val.property.1 (fun i =>
      congrArg (fun d : Fin n → Tˣ => (d i).val) p.property),
    unitriangular_entries p.val.property.2 (fun i =>
      congrArg (fun d : Fin n → Tˣ => ((d i)⁻¹).val) p.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem kernelToUnitriangular_injective :
    Function.Injective (kernelToUnitriangular (A := A) (n := n) (T := T)) := by
  intro p q h
  have hv : p.val.val = q.val.val := congrArg (fun z : Unitriangular.Point A n T => z.val) h
  exact Subtype.ext (Subtype.ext hv)

theorem point_solvable : Group.IsSolvable (Point A n T) := by
  letI : Group.IsNilpotent (Unitriangular.Point A n T) := Unitriangular.point_isNilpotent
  letI : Group.IsSolvable (diagonal (A := A) (n := n) (T := T)).ker :=
    Group.isSolvable_of_isSolvable_injective kernelToUnitriangular_injective
  exact Group.isSolvable_of_ker_le_range
    (diagonal (A := A) (n := n) (T := T)).ker.subtype diagonal (by
      intro p hp
      exact ⟨⟨p,hp⟩,rfl⟩)

/-- A GL subgroup satisfying both upper equations maps injectively
into the same triangular point subgroup. -/
def subgroupHom
    (H : Subgroup (NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T))
    (hH : ∀ p ∈ H, upper p.matrix ∧ upper p.inverse) : H →* Point A n T where
  toFun p := ⟨p.val,hH p.val p.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem subgroupHom_injective
    (H : Subgroup (NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T))
    (hH : ∀ p ∈ H, upper p.matrix ∧ upper p.inverse) :
    Function.Injective (subgroupHom H hH) := by
  intro p q h
  exact Subtype.ext (congrArg (fun z : Point A n T => z.val) h)

theorem subgroup_solvable
    (H : Subgroup (NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T))
    (hH : ∀ p ∈ H, upper p.matrix ∧ upper p.inverse) : Group.IsSolvable H := by
  letI : Group.IsSolvable (Point A n T) := point_solvable
  exact Group.isSolvable_of_isSolvable_injective (subgroupHom_injective H hH)

/-- The image is solvable from equations on source elements. -/
theorem image_solvable {G : Type u} [Group G]
    (f : G →* NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T)
    (H : Subgroup G) (hH : ∀ p ∈ H, upper (f p).matrix ∧ upper (f p).inverse) :
    Group.IsSolvable (H.map f) := by
  apply subgroup_solvable
  rintro p ⟨q,hq,rfl⟩
  exact hH q hq

end LocalDensityMass.TriangularPoints

namespace LocalDensityMass.SolvableRepresentationKernel
variable {G P Q : Type u} [Group G] [Group P] [Group Q]

/-- Injective postcomposition retains the kernel's solvability. -/
def postcomposeKernelHom (f : G →* P) (i : P →* Q) (hi : Function.Injective i) :
    (i.comp f).ker →* f.ker where
  toFun p := ⟨p.val,hi (p.property.trans (map_one i).symm)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem postcomposeKernelHom_injective (f : G →* P) (i : P →* Q) (hi : Function.Injective i) :
    Function.Injective (postcomposeKernelHom f i hi) := by
  intro p q h
  exact Subtype.ext (congrArg (fun z : f.ker => z.val) h)

theorem postcompose_kernel_solvable (f : G →* P) [Group.IsSolvable f.ker]
    (i : P →* Q) (hi : Function.Injective i) : Group.IsSolvable (i.comp f).ker :=
  Group.isSolvable_of_isSolvable_injective (postcomposeKernelHom_injective f i hi)
end LocalDensityMass.SolvableRepresentationKernel

namespace LocalDensityMass.LoweringBasis
open Module
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {d N : ℕ} (a : Basis (Fin d) K V) (b : Basis (Fin N) K V)
  (T : Type u) [CommRing T] [Algebra K T]

/-- Both inverse arrays return after reversing the basis change. -/
theorem pointConjugate_reverse
    (p : NaiveOrthogonal.Point (0 : Matrix (Fin d) (Fin d) K) T) :
    pointConjugate b a T (pointConjugate a b T p) = p := by
  apply NaiveOrthogonal.Point.ext <;> exact conjugate_reverse a b T _

/-- The scalar basis change is a group equivalence, with both inverse fields. -/
def pointConjugateMulEquiv :
    NaiveOrthogonal.Point (0 : Matrix (Fin d) (Fin d) K) T ≃*
      NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) K) T where
  toFun := pointConjugate a b T
  invFun := pointConjugate b a T
  left_inv := pointConjugate_reverse a b T
  right_inv := pointConjugate_reverse b a T
  map_mul' := (pointConjugateHom a b T).map_mul
end LocalDensityMass.LoweringBasis
