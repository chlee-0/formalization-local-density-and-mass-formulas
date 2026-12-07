import LocalDensityMass.Foundations.OrthogonalGroups.RegularQuadraticEigenbasis

/-! The one-dimensional polar radical and a regular point.
A complement carries the whole restricted Q; its isometry extends by identity
on the radical. Characteristic polynomials use eigenbasis matrices. -/
noncomputable section
open Module Submodule Polynomial
universe u
namespace LocalDensityMass.Quadratic
variable {K V : Type u} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V)

omit [CharP K 2] in
/-- A complement to the entire polar kernel has nondegenerate
restricted polar form. No quotient-to-quadratic-form substitution is used. -/
theorem complementQuadratic_nondegenerate (R C : Submodule K V) (hPC : IsCompl R C)
    (hker : LinearMap.ker Q.polarBilin = R) :
    (complementQuadratic Q C).polarBilin.Nondegenerate := by
  have hRef : (complementQuadratic Q C).polarBilin.IsRefl :=
    fun x y h => (QuadraticMap.polar_comm (complementQuadratic Q C) y x).trans h
  apply hRef.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply Subtype.ext
  have hxker : (x:V) ∈ LinearMap.ker Q.polarBilin := by
    apply LinearMap.mem_ker.mpr
    ext y
    obtain ⟨⟨p,c⟩,rfl⟩ := (R.prodEquivOfIsCompl C hPC).surjective y
    change QuadraticMap.polar Q (x:V) ((p:V)+(c:V)) = 0
    have hp : (p:V) ∈ LinearMap.ker Q.polarBilin := hker.symm ▸ p.property
    have hpx : QuadraticMap.polar Q (p:V) (x:V) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hp) x
    rw [QuadraticMap.polar_add_right,QuadraticMap.polar_comm Q (x:V) (p:V),hpx]
    exact zero_add _ |>.trans (hx c)
  have hd : C ⊓ R ≤ ⊥ := disjoint_iff_inf_le.mp hPC.disjoint.symm
  exact hd ⟨x.property,hker ▸ hxker⟩

/-- A nonzero one-dimensional polar radical gets the SINGLE eigenvalue one;
the complementary quadratic form supplies all other distinct
reciprocal eigenvalues. The whole isometry is still an even word. -/
theorem exists_radical_line_even_eigenbasis [IsAlgClosed K] [FiniteDimensional K V]
    (r : V) (hr : r ≠ 0) (hker : LinearMap.ker Q.polarBilin = span K {r}) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι K V) (μ : ι → K) (g : orthogonalGroup Q),
      Function.Injective μ ∧ g ∈ quadraticEvenSymmetrySubgroup Q ∧ ∀ j, g.val (b j) = μ j • b j := by
  classical
  let R := span K ({r} : Set V)
  obtain ⟨C,hPC⟩ := R.exists_isCompl
  have horth (p : R) (c : C) : QuadraticMap.polar Q p c = 0 := by
    have hp : (p:V) ∈ LinearMap.ker Q.polarBilin := hker.symm ▸ p.property
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hp) c
  have hNC := complementQuadratic_nondegenerate Q R C hPC hker
  obtain ⟨ι,hι,bC,μ,c,hμ,hμS,hc,hcb⟩ := exists_even_eigenbasis_avoiding (complementQuadratic Q C) hNC {1}
  letI := hι
  obtain ⟨bR⟩ : Nonempty (Basis PUnit.{u+1} K R) := by
    apply (Basis.basis_singleton_iff _).mpr
    refine ⟨⟨r,mem_span_singleton_self r⟩,?_,?_⟩
    · intro h; exact hr (congrArg Subtype.val h)
    · intro y
      obtain ⟨t,ht⟩ := mem_span_singleton.mp y.property
      exact ⟨t,Subtype.ext ht⟩
  let g := quadraticComplementExtensionHom Q R C hPC horth c
  have hg : g ∈ quadraticEvenSymmetrySubgroup Q := quadraticComplementExtensionHom_even Q R C hPC horth hc
  let b := (bR.prod bC).map (R.prodEquivOfIsCompl C hPC)
  have hbL (j : PUnit.{u+1}) : b (Sum.inl j) = (bR j : V) := by
    change (R.prodEquivOfIsCompl C hPC) ((bR.prod bC) (Sum.inl j)) = _
    change (((bR.prod bC) (Sum.inl j)).1 : V) + (((bR.prod bC) (Sum.inl j)).2 : V) = _
    rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,ZeroMemClass.coe_zero,add_zero]
  have hbR (j : ι) : b (Sum.inr j) = (bC j : V) := by
    change (R.prodEquivOfIsCompl C hPC) ((bR.prod bC) (Sum.inr j)) = _
    change (((bR.prod bC) (Sum.inr j)).1 : V) + (((bR.prod bC) (Sum.inr j)).2 : V) = _
    rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,ZeroMemClass.coe_zero,zero_add]
  have hμ1 (j : ι) : 1 ≠ μ j := by intro h; exact hμS j (by simp [← h])
  refine ⟨PUnit.{u+1} ⊕ ι,inferInstance,b,Sum.elim (fun _ => 1) μ,g,?_,hg,?_⟩
  · have hone : Function.Injective (fun _ : PUnit.{u+1} => (1:K)) := fun _ _ _ => Subsingleton.elim _ _
    exact hone.sumElim hμ (fun _ j => hμ1 j)
  · intro j
    cases j with
    | inl j =>
      rw [hbL]
      have h := quadraticComplementExtensionHom_sum Q R C hPC horth c (bR j) 0
      simpa only [ZeroMemClass.coe_zero,map_zero,add_zero,Sum.elim_inl,one_smul] using h
    | inr j =>
      rw [hbR]
      have h := quadraticComplementExtensionHom_sum Q R C hPC horth c 0 (bC j)
      simp only [ZeroMemClass.coe_zero,zero_add] at h
      change g.val (bC j) = μ j • (bC j : V)
      rw [h,hcb]
      rfl

omit [CharP K 2] in
/-- The entire characteristic polynomial of a distinct eigenbasis is
separable, including the empty basis and zero vector space. -/
theorem charpoly_separable_of_distinct_eigenbasis [FiniteDimensional K V]
    {ι : Type u} [Fintype ι] (b : Basis ι K V) (μ : ι → K)
    (hμ : Function.Injective μ) (f : V →ₗ[K] V) (hf : ∀ j, f (b j) = μ j • b j) :
    f.charpoly.Separable := by
  classical
  have hm : LinearMap.toMatrix b b f = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply,hf]
    simp only [map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
    by_cases h : i = j
    · subst j; simp
    · simp [h,Ne.symm h]
  rw [← LinearMap.charpoly_toMatrix f b,hm,Matrix.charpoly_diagonal]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr hμ

end LocalDensityMass.Quadratic
