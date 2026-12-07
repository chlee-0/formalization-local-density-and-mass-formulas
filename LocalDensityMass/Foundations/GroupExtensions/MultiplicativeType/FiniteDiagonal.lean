import Mathlib.RingTheory.Noetherian.Basic

/-! The finite-support calculation for the split case of Conrad (B.3.1).
A diagonal coefficient array written as a finite sum of outer products has finite
support over a Noetherian ring. The row-span argument also covers nilpotent coefficients. -/

namespace LocalDensityMass.Foundations.ConradB35

private def rowEvaluation {A ι : Type*} [CommRing A] [Fintype ι] (v : ι → A) :
    (ι → A) →ₗ[A] A where
  toFun u := ∑ i, u i * v i
  map_add' u w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [mul_assoc, Finset.mul_sum]

/-- If (u_x cdot v_y = 0) for (x \ne y), only finitely many diagonal entries are nonzero. -/
theorem finite_support_diagonal {A ι M : Type*} [CommRing A] [IsNoetherianRing A]
    [Fintype ι] (u v : M → ι → A) (c : M → A)
    (hoff : ∀ x y, x ≠ y → (∑ i, u x i * v y i) = 0)
    (hdiag : ∀ x, (∑ i, u x i * v x i) = c x) :
    (Function.support c).Finite := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (Set.range u)).mp
      (IsNoetherian.noetherian _)
  have hsubset : u '' Function.support c ⊆ (s : Set (ι → A)) := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hx'
    let L := rowEvaluation (v x)
    have hle : Submodule.span A (s : Set (ι → A)) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      intro w hw
      obtain ⟨y, rfl⟩ := hs hw
      have hy : y ≠ x := fun h => hx' (h ▸ hw)
      exact LinearMap.mem_ker.mpr (hoff y x hy)
    have hrow : u x ∈ Submodule.span A (s : Set (ι → A)) := by
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self x)
    exact hx ((hdiag x).symm.trans (LinearMap.mem_ker.mp (hle hrow)))
  apply Set.Finite.of_finite_image (s.finite_toSet.subset hsubset)
  intro x hx y _ hxy
  by_contra hne
  have hzero := hoff y x (Ne.symm hne)
  rw [← hxy, hdiag] at hzero
  exact hx hzero

end LocalDensityMass.Foundations.ConradB35
