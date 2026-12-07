import LocalDensityMass.Geometry.Components.ReflectionAndDickson.OrthogonalDicksonHom

/-! The even-word subgroup is the kernel of the moved-rank
character. The word argument includes zero carriers and chooses no reflection. -/
noncomputable section
universe u
namespace LocalDensityMass.Quadratic
variable {K V : Type u} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V)

/-- Every symmetry word is even, or one symmetry makes it
 even. No nonzero vector or reference reflection is required. -/
theorem symmetry_word_even_or_symmetry_even (g : orthogonalGroup Q)
    (hg : g ∈ quadraticSymmetrySubgroup Q) :
    g ∈ quadraticEvenSymmetrySubgroup Q ∨
      ∃ (v : V) (hv : Q v ≠ 0), quadraticSymmetry Q v hv * g ∈ quadraticEvenSymmetrySubgroup Q := by
  let P := fun a : orthogonalGroup Q => a ∈ quadraticEvenSymmetrySubgroup Q ∨
    ∃ (v : V) (hv : Q v ≠ 0), quadraticSymmetry Q v hv * a ∈ quadraticEvenSymmetrySubgroup Q
  have hstep (v : V) (hv : Q v ≠ 0) (y : orthogonalGroup Q) (hy : P y) :
      P (quadraticSymmetry Q v hv * y) := by
    have hh (w : V) (hw : Q w ≠ 0) : quadraticSymmetry Q w hw * quadraticSymmetry Q w hw = 1 := by
      exact (congrArg (fun a : orthogonalGroup Q => a * quadraticSymmetry Q w hw)
        (quadraticSymmetry_inv Q w hw)).symm.trans (inv_mul_cancel _)
    rcases hy with hy | ⟨w,hw,hy⟩
    · exact Or.inr ⟨v,hv,by rwa [← mul_assoc,hh,one_mul]⟩
    · apply Or.inl
      have hp := (quadraticEvenSymmetrySubgroup Q).mul_mem (quadraticSymmetry_pair_mem Q v hv w hw) hy
      rwa [mul_assoc,← mul_assoc (quadraticSymmetry Q w hw),hh,one_mul] at hp
  change P g
  apply Subgroup.closure_induction_left (p := fun a _ => P a) ?_ ?_ ?_ hg
  · exact Or.inl (Subgroup.one_mem _)
  · rintro _ ⟨v,hv,rfl⟩ y _ hy
    exact hstep v hv y hy
  · rintro _ ⟨v,hv,rfl⟩ y _ hy
    rw [quadraticSymmetry_inv]
    exact hstep v hv y hy

variable [FiniteDimensional K V] [IsAlgClosed K]

/-- Rank parity detects EXACTLY the even words. -/
theorem dicksonValue_eq_zero_iff_even (hN : Q.polarBilin.Nondegenerate) (g : orthogonalGroup Q) :
    dicksonValue Q g = 0 ↔ g ∈ quadraticEvenSymmetrySubgroup Q := by
  constructor
  · intro hg
    have hw : g ∈ quadraticSymmetrySubgroup Q := by
      rw [quadraticSymmetrySubgroup_eq_top_of_nondegenerate Q hN]
      trivial
    rcases symmetry_word_even_or_symmetry_even Q g hw with he | ⟨v,hv,he⟩
    · exact he
    · have hd := evenSymmetry_le_dickson_kernel Q hN he
      change dicksonValue Q (quadraticSymmetry Q v hv * g) = 0 at hd
      rw [dicksonValue_symmetry_mul Q hN,hg,zero_add] at hd
      exact (one_ne_zero hd).elim
  · intro hg
    exact evenSymmetry_le_dickson_kernel Q hN hg

theorem dicksonHom_kernel (hN : Q.polarBilin.Nondegenerate) :
    (dicksonHom Q hN).ker = quadraticEvenSymmetrySubgroup Q := by
  ext g
  exact dicksonValue_eq_zero_iff_even Q hN g

end LocalDensityMass.Quadratic
