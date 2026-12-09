import LocalDensityMass.Foundations.OrthogonalGroups.GeometricRegularOrthogonal
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticComplementExtension
import LocalDensityMass.Lattice.GeometricHyperbolicSplitting

/-! Recursive whole-space eigenbasis with distinct eigenvalues for regular
geometric quadratic forms. The isometry remains an even symmetry word. -/
noncomputable section
open Module Submodule Polynomial
universe u
namespace LocalDensityMass.Quadratic

/-- Recursive eigenbasis construction, with an empty zero-space branch
and eigenvalues avoiding ANY prescribed finite set. No basis or diagonalizable
point is supplied; induction uses the true nondegenerate polar complement. -/
theorem exists_even_eigenbasis_avoiding
    {K V : Type u} [Field K] [CharP K 2] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hN : Q.polarBilin.Nondegenerate) (S : Finset K) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι K V) (μ : ι → K) (g : orthogonalGroup Q),
      Function.Injective μ ∧ (∀ j, μ j ∉ S) ∧ g ∈ quadraticEvenSymmetrySubgroup Q ∧
        ∀ j, g.val (b j) = μ j • b j := by
  classical
  by_cases hz : finrank K V = 0
  · letI : Subsingleton V := Module.finrank_zero_iff.mp hz
    refine ⟨PEmpty.{u+1},inferInstance,Basis.empty V,PEmpty.elim,1,?_,?_,Subgroup.one_mem _,?_⟩
    · intro i; exact PEmpty.elim i
    · intro i; exact PEmpty.elim i
    · intro i; exact PEmpty.elim i
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨e,f,he,hf,hef⟩ := exists_hyperbolic_pair Q hN x hx
  let P := span K ({e,f} : Set V)
  let C := LinearMap.BilinForm.orthogonal Q.polarBilin P
  obtain ⟨hPC,hCN,hClt⟩ := hyperbolic_pair_complement Q hN e f hef
  have horth (p : P) (c : C) : QuadraticMap.polar Q p c = 0 := c.property p p.property
  have hNC : (complementQuadratic Q C).polarBilin.Nondegenerate := hCN
  obtain ⟨ι,hι,bC,μ,c,hμ,hμS,hc,hcb⟩ := exists_even_eigenbasis_avoiding (complementQuadratic Q C) hNC S
  letI := hι
  let S' := S ∪ Finset.univ.image μ
  obtain ⟨t,ht,_,hti,htS,htiS⟩ := exists_reciprocal_pair_avoiding S'
  obtain ⟨a,ha,hae,haf,haC⟩ := exists_hyperbolic_diagonal Q e f he hf hef t ht
  let d := quadraticComplementExtensionHom Q P C hPC horth c
  have hd : d ∈ quadraticEvenSymmetrySubgroup Q := quadraticComplementExtensionHom_even Q P C hPC horth hc
  have hdP (p : P) : d.val p = (p:V) := by
    have h := quadraticComplementExtensionHom_sum Q P C hPC horth c p 0
    simpa only [ZeroMemClass.coe_zero,map_zero,add_zero] using h
  have hdC (v : C) : d.val v = (c.val v : V) := by
    have h := quadraticComplementExtensionHom_sum Q P C hPC horth c 0 v
    simpa only [ZeroMemClass.coe_zero,zero_add] using h
  have haC' (v : C) : a.val v = (v:V) := by
    apply haC v
    · exact (QuadraticMap.polar_comm Q v e).trans (v.property e (subset_span (by simp)))
    · exact (QuadraticMap.polar_comm Q v f).trans (v.property f (subset_span (by simp)))
  obtain ⟨bP,hbPe,hbPf⟩ := exists_hyperbolic_plane_basis Q e f hef
  let b := (bP.prod bC).map (P.prodEquivOfIsCompl C hPC)
  have hbL (j : Fin 2) : b (Sum.inl j) = (bP j : V) := by
    change (P.prodEquivOfIsCompl C hPC) ((bP.prod bC) (Sum.inl j)) = _
    change (((bP.prod bC) (Sum.inl j)).1 : V) + (((bP.prod bC) (Sum.inl j)).2 : V) = _
    rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,ZeroMemClass.coe_zero,add_zero]
  have hbR (j : ι) : b (Sum.inr j) = (bC j : V) := by
    change (P.prodEquivOfIsCompl C hPC) ((bP.prod bC) (Sum.inr j)) = _
    change (((bP.prod bC) (Sum.inr j)).1 : V) + (((bP.prod bC) (Sum.inr j)).2 : V) = _
    rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,ZeroMemClass.coe_zero,zero_add]
  let ν : Fin 2 → K := ![t,t⁻¹]
  have hν : Function.Injective ν := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all [ν]
  have hνμ (j : Fin 2) (k : ι) : ν j ≠ μ k := by
    have hk : μ k ∈ S' := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    fin_cases j
    · change t ≠ μ k
      intro h; exact htS (h ▸ hk)
    · change t⁻¹ ≠ μ k
      intro h; exact htiS (h ▸ hk)
  refine ⟨Fin 2 ⊕ ι,inferInstance,b,Sum.elim ν μ,a*d,hν.sumElim hμ hνμ,?_,
    (quadraticEvenSymmetrySubgroup Q).mul_mem ha hd,?_⟩
  · intro j
    cases j with
    | inl j =>
      fin_cases j
      · exact fun h => htS (Finset.mem_union_left _ h)
      · exact fun h => htiS (Finset.mem_union_left _ h)
    | inr j => exact hμS j
  · intro j
    cases j with
    | inl j =>
      rw [hbL]
      change a.val (d.val (bP j)) = _
      rw [hdP]
      fin_cases j
      · change a.val (bP 0 : V) = t • (bP 0 : V)
        rw [hbPe,hae]
      · change a.val (bP 1 : V) = t⁻¹ • (bP 1 : V)
        rw [hbPf,haf]
    | inr j =>
      rw [hbR]
      change a.val (d.val (bC j)) = _
      rw [hdC,hcb]
      change a.val (μ j • (bC j : V)) = _
      rw [map_smul,haC']
      rfl
termination_by finrank K V

end LocalDensityMass.Quadratic
