import LocalDensityMass.LocalDensity.Odd.GramStabilizerIntegralPoints
import LocalDensityMass.LocalDensity.Odd.GramTransverseScaleOrder

/-! Integral points of the odd stabilizer in the basis used by the
transverse Gram-error chart. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

private def groupedToSorted : J.GroupedIndex ≃ Fin n :=
  (Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).trans
      (Tuple.sort J.scale).symm

private theorem groupedToSorted_symm_label (i : Fin n) :
    ((J.groupedToSorted.symm i).2 : Fin n) = Tuple.sort J.scale i := by
  let labels : J.GroupedIndex ≃ Fin n :=
    Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
      (fun a => Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  exact labels.apply_symm_apply (Tuple.sort J.scale i)

variable (R : Type*) [CommRing R] [Algebra A R]

/-- Reindex a grouped matrix by the same scale sort as the transverse chart. -/
def sortedMatrixAlgEquiv :
    Matrix J.GroupedIndex J.GroupedIndex R ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  Matrix.reindexAlgEquiv R R J.groupedToSorted

/-- The Gram matrix of the lattice in the scale-sorted integral basis,
extended to the coefficient algebra. -/
def sortedGram : Matrix (Fin n) (Fin n) R :=
  (LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map
    (algebraMap A R)

/-- The sorted integral Gram comes from the grouped Gram by permutation. -/
theorem sortedMatrixAlgEquiv_groupedGram :
    J.sortedMatrixAlgEquiv R (J.groupedGram R) = J.sortedGram R := by
  unfold sortedGram
  rw [J.gram_in_sorted_scale_basis]
  ext i j
  let e := J.groupedToSorted
  change J.groupedGram R (e.symm i) (e.symm j) =
    algebraMap A R (Matrix.diagonal
      (fun k => π ^ J.scale (Tuple.sort J.scale k) * (J.unit (Tuple.sort J.scale k) : A))
      i j)
  by_cases h : i = j
  · subst j
    rw [groupedGram, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, map_mul, map_pow]
    have hlabel := J.groupedToSorted_symm_label i
    have hscale : (e.symm i).1.val = J.scale (Tuple.sort J.scale i) :=
      (e.symm i).2.property.symm.trans (congrArg J.scale hlabel)
    have hunit : algebraMap A R (J.unit ((e.symm i).2 : Fin n) : A) =
        algebraMap A R (J.unit (Tuple.sort J.scale i) : A) :=
      congrArg (fun l : Fin n => algebraMap A R (J.unit l : A)) hlabel
    exact congrArg₂ (fun x y : R => x * y)
      (congrArg (fun s : ℕ => algebraMap A R π ^ s) hscale) hunit
  · have h' : e.symm i ≠ e.symm j := fun hij => h (e.symm.injective hij)
    simp only [groupedGram, Matrix.diagonal_apply_ne _ h', Matrix.diagonal_apply_ne _ h,
      map_zero]

variable {R}

/-- The represented points with regular uniformizer are exactly the
unit isometries of the Gram in the sorted basis. -/
def gramStabilizerSortedEquiv (hπ : IsLeftRegular (algebraMap A R π)) :
    (J.GramStabilizerAlgebra →ₐ[A] R) ≃
      {X : Matrix (Fin n) (Fin n) R // IsUnit X ∧ Xᵀ * J.sortedGram R * X = J.sortedGram R} :=
  (J.gramStabilizerIntegralEquiv hπ).trans <|
    (J.sortedMatrixAlgEquiv R).toEquiv.subtypeEquiv fun X => by
      let E := J.sortedMatrixAlgEquiv R
      change (IsUnit X ∧ _) ↔ (IsUnit (E X) ∧ _)
      apply and_congr
      · exact ⟨fun h => h.map E.toMonoidHom, fun h => by simpa using h.map E.symm.toMonoidHom⟩
      · have ht : E Xᵀ = (E X)ᵀ := rfl
        have hg : E (J.groupedGram R) = J.sortedGram R := J.sortedMatrixAlgEquiv_groupedGram R
        have hm : E (Xᵀ * J.groupedGram R * X) = (E X)ᵀ * J.sortedGram R * E X := by
          simp only [map_mul, ht, hg]
        change _ = _ ↔ (E X)ᵀ * J.sortedGram R * E X = J.sortedGram R
        rw [← hm, ← hg, E.injective.eq_iff]

/-- The sorted matrix reads the evaluated weighted entries. -/
theorem gramStabilizerSortedEquiv_matrix (hπ : IsLeftRegular (algebraMap A R π))
    (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    (J.gramStabilizerSortedEquiv hπ f).val =
      J.sortedMatrixAlgEquiv R (J.weightedEnd (J.gramStabilizerEquiv f).val) :=
  rfl

/-- Matrix reindexing commutes with every coefficient map, including quotient
maps at every congruence depth. -/
theorem sortedMatrixAlgEquiv_map {T : Type*} [CommRing T] [Algebra A T]
    (g : R →ₐ[A] T) (X : Matrix J.GroupedIndex J.GroupedIndex R) :
    J.sortedMatrixAlgEquiv T (X.map g) = (J.sortedMatrixAlgEquiv R X).map g :=
  rfl

/-- The sorted coordinates of the represented points are natural
where the image of the uniformizer remains regular. -/
theorem gramStabilizerSortedEquiv_naturality {T : Type*} [CommRing T] [Algebra A T]
    (hπ : IsLeftRegular (algebraMap A R π)) (hπT : IsLeftRegular (algebraMap A T π))
    (g : R →ₐ[A] T) (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    (J.gramStabilizerSortedEquiv hπT (g.comp f)).val =
      (J.gramStabilizerSortedEquiv hπ f).val.map g := by
  have h :
      (J.gramStabilizerSortedEquiv hπT (g.comp f)).val =
        J.sortedMatrixAlgEquiv T (J.gramStabilizerIntegralEquiv hπT (g.comp f)).val :=
    rfl
  rw [h, J.gramStabilizerIntegralEquiv_naturality hπ hπT g f]
  exact J.sortedMatrixAlgEquiv_map g (J.gramStabilizerIntegralEquiv hπ f).val

/-- Ordinary matrix congruence is preserved and reflected by the same
permutation, for every ideal and hence for all powers of the uniformizer. -/
theorem sortedMatrixAlgEquiv_entry_congruent_iff
    (I : Ideal R) (X Y : Matrix J.GroupedIndex J.GroupedIndex R) :
    (∀ i j, (J.sortedMatrixAlgEquiv R X) i j - (J.sortedMatrixAlgEquiv R Y) i j ∈ I) ↔
      ∀ a b, X a b - Y a b ∈ I := by
  let e := J.groupedToSorted
  change (∀ i j, X (e.symm i) (e.symm j) - Y (e.symm i) (e.symm j) ∈ I) ↔ _
  constructor
  · intro h a b
    simpa only [e.symm_apply_apply] using h (e a) (e b)
  · intro h i j
    exact h (e.symm i) (e.symm j)

end LocalDensity.Odd.JordanBasis

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} {L : BasedLattice A F n}
  {π : A} (J : JordanBasis L π) {R : Type*} [CommRing R] [Algebra A R]

/-- Equality after specializing the represented points to a quotient
is detected by the differences of the divided entries. -/
theorem gramStabilizer_reduce_eq_iff (I : Ideal R)
    (f g : J.GramStabilizerAlgebra →ₐ[A] R) :
    (Ideal.Quotient.mkₐ A I).comp f = (Ideal.Quotient.mkₐ A I).comp g ↔
      ∀ a b : J.GroupedIndex,
        (J.gramStabilizerEquiv f).val a.1 b.1 a.2 b.2 -
          (J.gramStabilizerEquiv g).val a.1 b.1 a.2 b.2 ∈ I := by
  let q := Ideal.Quotient.mkₐ A I
  change q.comp f = q.comp g ↔ _
  constructor
  · intro h a b
    have h' := congrArg (fun pt =>
      (J.gramStabilizerEquiv pt).val a.1 b.1 a.2 b.2) h
    rw [J.gramStabilizerEquiv_naturality, J.gramStabilizerEquiv_naturality] at h'
    exact Ideal.Quotient.eq.mp h'
  · intro h
    apply J.gramStabilizerEquiv.injective
    rw [J.gramStabilizerEquiv_naturality, J.gramStabilizerEquiv_naturality]
    apply Subtype.ext
    funext i j a b
    exact Ideal.Quotient.eq.mpr (h ⟨i, a⟩ ⟨j, b⟩)

private theorem mul_pow_mem_pow_add_iff {t : R} (ht : IsLeftRegular t)
    (d k : ℕ) (x : R) :
    t ^ d * x ∈ (Ideal.span ({t} : Set R)) ^ (d + k) ↔
      x ∈ (Ideal.span ({t} : Set R)) ^ k := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton, pow_add]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, ht.pow d (hz.trans (mul_assoc _ _ _))⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (mul_assoc _ _ _).symm⟩

/-- The depth-`k` congruence on divided points in the sorted ordinary
matrix uses depth `k + max(sⱼ - sᵢ, 0)` in entry `(i,j)`. -/
theorem gramStabilizerSorted_reduce_eq_iff (hπ : IsLeftRegular (algebraMap A R π))
    (k : ℕ) (f g : J.GramStabilizerAlgebra →ₐ[A] R) :
    let I := Ideal.span ({algebraMap A R π} : Set R)
    let s := J.scale ∘ Tuple.sort J.scale
    (Ideal.Quotient.mkₐ A (I ^ k)).comp f = (Ideal.Quotient.mkₐ A (I ^ k)).comp g ↔
      ∀ i j, (J.gramStabilizerSortedEquiv hπ f).val i j -
        (J.gramStabilizerSortedEquiv hπ g).val i j ∈ I ^ (s j - s i + k) := by
  dsimp only
  let t := algebraMap A R π
  let I := Ideal.span ({t} : Set R)
  let e := J.groupedToSorted
  let s := J.scale ∘ Tuple.sort J.scale
  let x := (J.gramStabilizerEquiv f).val
  let y := (J.gramStabilizerEquiv g).val
  rw [J.gramStabilizer_reduce_eq_iff, J.gramStabilizerSortedEquiv_matrix,
    J.gramStabilizerSortedEquiv_matrix]
  have hs (i : Fin n) : (e.symm i).1.val = s i :=
    (e.symm i).2.property.symm.trans (congrArg J.scale (J.groupedToSorted_symm_label i))
  have hentry (i j : Fin n) :
      (J.sortedMatrixAlgEquiv R (J.weightedEnd x)) i j -
        (J.sortedMatrixAlgEquiv R (J.weightedEnd y)) i j ∈ I ^ (s j - s i + k) ↔
      x (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2 -
        y (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2 ∈ I ^ k := by
    let a := e.symm i
    let b := e.symm j
    change t ^ (b.1.val - a.1.val) * x a.1 b.1 a.2 b.2 -
      t ^ (b.1.val - a.1.val) * y a.1 b.1 a.2 b.2 ∈ I ^ (s j - s i + k) ↔ _
    have hd : b.1.val - a.1.val = s j - s i := congrArg₂ (· - ·) (hs j) (hs i)
    rw [hd, ← mul_sub]
    exact mul_pow_mem_pow_add_iff hπ (s j - s i) k _
  constructor
  · intro h i j
    exact (hentry i j).2 (h (e.symm i) (e.symm j))
  · intro h a b
    have hi := (hentry (e a) (e b)).1 (h (e a) (e b))
    exact Eq.mp (congrArg₂ (fun a b : J.GroupedIndex =>
      x a.1 b.1 a.2 b.2 - y a.1 b.1 a.2 b.2 ∈ I ^ k)
      (e.symm_apply_apply a) (e.symm_apply_apply b)) hi

end LocalDensity.Odd.JordanBasis

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} {L : BasedLattice A F n}
  {π : A} (J : JordanBasis L π) {R : Type*} [CommRing R] [Algebra A R]

/-- On integral stabilizer points, ordinary reduction in the sorted
basis detects the divided point over the same quotient. -/
theorem gramStabilizerSorted_ordinary_reduce_eq_iff
    (hπ : IsLeftRegular (algebraMap A R π)) (I : Ideal R)
    (f g : J.GramStabilizerAlgebra →ₐ[A] R) :
    let q := Ideal.Quotient.mkₐ A I
    (J.gramStabilizerSortedEquiv hπ f).val.map q =
      (J.gramStabilizerSortedEquiv hπ g).val.map q ↔ q.comp f = q.comp g := by
  let q := Ideal.Quotient.mkₐ A I
  change (J.gramStabilizerSortedEquiv hπ f).val.map q =
    (J.gramStabilizerSortedEquiv hπ g).val.map q ↔ _
  rw [J.gramStabilizerSortedEquiv_matrix, J.gramStabilizerSortedEquiv_matrix,
    ← J.sortedMatrixAlgEquiv_map q, ← J.sortedMatrixAlgEquiv_map q,
    (J.sortedMatrixAlgEquiv (R ⧸ I)).injective.eq_iff,
    ← J.gramStabilizerIntegralEquiv_matrix hπ, ← J.gramStabilizerIntegralEquiv_matrix hπ]
  exact J.gramStabilizerIntegralEquiv_map_eq_iff hπ q f g

end LocalDensity.Odd.JordanBasis
