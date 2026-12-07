import LocalDensityMass.LocalDensity.Odd.GramTransverseCoordinates
import LocalDensityMass.LocalDensity.Odd.GroupedGramExponents
import Mathlib.Data.Fin.Tuple.Sort

/-! Relate the scales of the upper transverse coordinates to the grouped minimum-scale exponent. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {n : ℕ}

private def orderedUpper (a b : Fin n) : Upper n :=
  ⟨(min a b, max a b), (min_le_left _ _).trans (le_max_left _ _)⟩

private theorem orderedUpper_comm (a b : Fin n) :
    orderedUpper a b = orderedUpper b a := by
  apply Subtype.ext
  exact Prod.ext (min_comm _ _) (max_comm _ _)

private theorem orderedUpper_self (p : Upper n) :
    orderedUpper p.val.1 p.val.2 = p := by
  apply Subtype.ext
  exact Prod.ext (min_eq_left p.property) (max_eq_right p.property)

private def moveUpper (e : Equiv.Perm (Fin n)) (p : Upper n) : Upper n :=
  orderedUpper (e p.val.1) (e p.val.2)

private theorem moveUpper_left_inv (e : Equiv.Perm (Fin n)) (p : Upper n) :
    moveUpper e.symm (moveUpper e p) = p := by
  change orderedUpper (e.symm (min (e p.val.1) (e p.val.2)))
    (e.symm (max (e p.val.1) (e p.val.2))) = p
  by_cases h : e p.val.1 ≤ e p.val.2
  · rw [min_eq_left h, max_eq_right h, e.symm_apply_apply, e.symm_apply_apply]
    exact orderedUpper_self p
  · have h' := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h', e.symm_apply_apply, e.symm_apply_apply, orderedUpper_comm]
    exact orderedUpper_self p

/-- Permute the underlying labels and choose the upper representative of
the resulting transpose pair, including the diagonal. -/
def upperPairReindex (e : Equiv.Perm (Fin n)) : Upper n ≃ Upper n where
  toFun := moveUpper e
  invFun := moveUpper e.symm
  left_inv := moveUpper_left_inv e
  right_inv := moveUpper_left_inv e.symm

/-- In any sorted order, an upper row scale is the smaller scale of its
pair. Permuting labels preserves the resulting full sum. -/
theorem upperRowScaleSum_eq_minimum (s : Fin n → ℕ) (e : Equiv.Perm (Fin n))
    (hs : Monotone (s ∘ e)) :
    (∑ p : Upper n, s (e p.val.1)) =
      ∑ p : Upper n, min (s p.val.1) (s p.val.2) := by
  classical
  apply Fintype.sum_equiv (upperPairReindex e)
  intro p
  change s (e p.val.1) =
    min (s (min (e p.val.1) (e p.val.2))) (s (max (e p.val.1) (e p.val.2)))
  have hScale : s (e p.val.1) ≤ s (e p.val.2) := hs p.property
  by_cases h : e p.val.1 ≤ e p.val.2
  · rw [min_eq_left h, max_eq_right h, min_eq_left hScale]
  · have h' := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h', min_eq_right hScale]

end LocalDensity.Odd.GramTransverseCoordinates

namespace LocalDensity.Odd.JordanBasis

open GramTransverseCoordinates

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- The scale sort reindexes the integral basis on the same lattice.
The diagonal entries retain the unit attached to each label. -/
theorem gram_in_sorted_scale_basis :
    let e := Tuple.sort J.scale
    LinearMap.BilinForm.toMatrix (J.basis.reindex e.symm) L.h =
      Matrix.diagonal (fun i => π ^ J.scale (e i) * (J.unit (e i) : A)) := by
  intro e
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, J.pairing, Matrix.diagonal_apply]
  simp only [e.apply_eq_iff_eq]

private def groupedLabelEquiv : J.GroupedIndex ≃ Fin n :=
  Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private def groupedUpperEquiv : Upper n ≃ J.AdmissibleDefectUpperPair :=
  let f := J.groupedLabelEquiv
  { toFun := fun p => ⟨(f.symm p.val.1, f.symm p.val.2), by
      change f (f.symm p.val.1) ≤ f (f.symm p.val.2)
      rw [f.apply_symm_apply, f.apply_symm_apply]
      exact p.property⟩
    invFun := fun p => ⟨(f p.val.1, f p.val.2), p.property⟩
    left_inv := fun p => Subtype.ext <| Prod.ext
      (f.apply_symm_apply p.val.1) (f.apply_symm_apply p.val.2)
    right_inv := fun p => Subtype.ext <| Prod.ext
      (f.symm_apply_apply p.val.1) (f.symm_apply_apply p.val.2) }

private theorem groupedLabelSymm_scale (i : Fin n) :
    J.scale i = (J.groupedLabelEquiv.symm i).1.val := by
  have h : (J.groupedLabelEquiv.symm i).2.val = i :=
    J.groupedLabelEquiv.apply_symm_apply i
  exact (congrArg J.scale h).symm.trans (J.groupedLabelEquiv.symm i).2.property

/-- The transverse Haar exponent in the sorted chart is the minimum-scale exponent of the existing grouped congruence count. -/
theorem sortedUpperRowScaleSum_eq_groupedMinimum :
    (∑ p : Upper n, J.scale (Tuple.sort J.scale p.val.1)) =
      ∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p := by
  classical
  rw [upperRowScaleSum_eq_minimum J.scale _ (Tuple.monotone_sort J.scale)]
  apply Fintype.sum_equiv J.groupedUpperEquiv
  intro p
  change min (J.scale p.val.1) (J.scale p.val.2) =
    min (J.groupedLabelEquiv.symm p.val.1).1.val (J.groupedLabelEquiv.symm p.val.2).1.val
  exact congrArg₂ min (J.groupedLabelSymm_scale p.val.1) (J.groupedLabelSymm_scale p.val.2)

end LocalDensity.Odd.JordanBasis
