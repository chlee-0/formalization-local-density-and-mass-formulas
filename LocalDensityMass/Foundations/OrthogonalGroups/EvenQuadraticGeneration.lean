import LocalDensityMass.Geometry.Kernel.SchemeKernel.NonsingularStabilizerKernel
import LocalDensityMass.Foundations.OrthogonalGroups.OddQuadraticGeneration

/-! Whole even quadratic symmetry generation, from hyperplane
restriction, odd generation there, and the entire two-element restriction kernel. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (Q : QuadraticForm K V) (r : V) (hQr : Q r = 1)
  (hN : Q.polarBilin.Nondegenerate)

include hQr hN in
/-- Every restricted Q-isometry lifts to a true ambient symmetry word fixing r. -/
theorem nonsingularRestriction_symmetry_words (g : orthogonalGroup (nonsingularPerpQuadratic Q r)) :
    ∃ h : nonsingularStabilizer Q r,
      h.val ∈ quadraticSymmetrySubgroup Q ∧ nonsingularRestrictionHom Q r h = g := by
  let S := (quadraticSymmetrySubgroup Q).comap (nonsingularStabilizer Q r).subtype
  have hmap : quadraticSymmetrySubgroup (nonsingularPerpQuadratic Q r) ≤
      S.map (nonsingularRestrictionHom Q r) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨nonsingularSymmetry Q r v hv,?_,nonsingularRestrictionHom_symmetry Q r v hv⟩
    exact quadraticSymmetry_mem Q v.val hv
  rw [nonsingularPerp_symmetry_generation Q r hQr hN] at hmap
  exact hmap (show g ∈ ⊤ from trivial)

include hQr hN in
/-- Every genuine nonsingular-vector stabilizer element is an ambient word. -/
theorem nonsingularStabilizer_mem_symmetry (g : nonsingularStabilizer Q r) :
    g.val ∈ quadraticSymmetrySubgroup Q := by
  obtain ⟨h,hh,hres⟩ := nonsingularRestriction_symmetry_words Q r hQr hN
    (nonsingularRestrictionHom Q r g)
  have hk : nonsingularRestrictionHom Q r (h⁻¹*g) = 1 := by
    rw [map_mul,map_inv,hres,inv_mul_cancel]
  have hkmem : (h⁻¹*g).val ∈ quadraticSymmetrySubgroup Q := by
    rcases nonsingularRestriction_kernel_cases Q r hN hQr (h⁻¹*g) hk with hid | hsym
    · rw [hid]; exact (quadraticSymmetrySubgroup Q).one_mem
    · rw [hsym]; exact quadraticSymmetry_mem Q r _
  have hprod := (quadraticSymmetrySubgroup Q).mul_mem hh hkmem
  simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left] using hprod

/-- Nondegenerate finite-dimensional geometric quadratic groups are generated
by symmetries. A zero vector space uses only the identity. -/
theorem quadraticSymmetrySubgroup_eq_top_of_nondegenerate
    {K V : Type*} [Field K] [CharP K 2] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hN : Q.polarBilin.Nondegenerate) :
    quadraticSymmetrySubgroup Q = ⊤ := by
  apply top_unique
  intro g _
  by_cases hz : ∀ x : V, x = 0
  · have hg : g = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      rw [hz x,map_zero]
      rfl
    rw [hg]
    exact (quadraticSymmetrySubgroup Q).one_mem
  · push_neg at hz
    obtain ⟨x,hx⟩ := hz
    obtain ⟨r,hr⟩ := exists_normalized_quadratic_vector Q hN x hx
    obtain ⟨a,ha,har⟩ := quadraticSymmetrySubgroup_correct_vector Q hN r
      (hr.symm ▸ one_ne_zero) g
    have hag : a*g ∈ quadraticSymmetrySubgroup Q :=
      nonsingularStabilizer_mem_symmetry Q r hr hN ⟨a*g,har⟩
    have h := (quadraticSymmetrySubgroup Q).mul_mem
      ((quadraticSymmetrySubgroup Q).inv_mem ha) hag
    simpa only [inv_mul_cancel_left] using h

end LocalDensityMass.Quadratic
