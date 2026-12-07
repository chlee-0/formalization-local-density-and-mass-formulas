import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticComplementExtension

/-! Finite geometric eigenbasis construction for the quadratic form.
Reciprocal pairs are chosen outside a finite forbidden set. -/
noncomputable section
open Module Submodule Polynomial
universe u
namespace LocalDensityMass.Quadratic
variable {K V : Type u} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V)

/-- A hyperbolic pair supplies a basis of its plane. -/
theorem exists_hyperbolic_plane_basis (e f : V) (hef : QuadraticMap.polar Q e f = 1) :
    ∃ b : Basis (Fin 2) K (span K ({e,f} : Set V)), (b 0 : V) = e ∧ (b 1 : V) = f := by
  have hfe : QuadraticMap.polar Q f e = 1 := (QuadraticMap.polar_comm Q f e).trans hef
  have hi : LinearIndependent K ![e,f] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hb : b = 0 := by
      have h := congrArg (Q.polarBilin e) hab
      simpa only [map_add,map_smul,map_zero,QuadraticMap.polarBilin_apply_apply,symmetry_polar_self,hef,smul_zero,zero_add,smul_eq_mul,mul_one,mul_zero,zero_mul] using h
    have ha : a = 0 := by
      have h := congrArg (Q.polarBilin f) hab
      simpa only [map_add,map_smul,map_zero,QuadraticMap.polarBilin_apply_apply,symmetry_polar_self,hfe,smul_zero,add_zero,smul_eq_mul,mul_one,mul_zero,zero_mul] using h
    exact ⟨ha,hb⟩
  have hspan : span K (Set.range ![e,f]) = span K ({e,f} : Set V) := by rw [Matrix.range_cons_cons_empty]
  let b := (Basis.span hi).map (LinearEquiv.ofEq _ _ hspan)
  refine ⟨b,?_,?_⟩
  · simp only [b,Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.span_apply,Matrix.cons_val_zero]
  · simp only [b,Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.span_apply,Matrix.cons_val_one,Matrix.cons_val_zero]

/-- A reciprocal pair avoiding a finite set, zero, one, and mutual equality.
The field may have arbitrary characteristic; infinitude is the only size input. -/
theorem exists_reciprocal_pair_avoiding {K : Type u} [Field K] [Infinite K]
    (S : Finset K) : ∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ t⁻¹ ∧ t ∉ S ∧ t⁻¹ ∉ S := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (S ∪ S.image Inv.inv ∪ {0,1,-1})
  have htS : t ∉ S := fun h => ht (by simp only [Finset.mem_union]; exact Or.inl (Or.inl h))
  have htI : t ∉ S.image Inv.inv := fun h => ht (by simp only [Finset.mem_union]; exact Or.inl (Or.inr h))
  have hz : t ≠ 0 := fun h => ht (by simp [h])
  have ho : t ≠ 1 := fun h => ht (by simp [h])
  have hn : t ≠ -1 := fun h => ht (by simp [h])
  refine ⟨t,hz,ho,?_,htS,?_⟩
  · intro h
    have hs : t^2 = 1 := by calc
      t^2 = t*t := pow_two t
      _ = t*t⁻¹ := congrArg (fun x => t*x) h
      _ = 1 := mul_inv_cancel₀ hz
    exact (sq_eq_one_iff.mp hs).elim ho hn
  · intro h
    exact htI (Finset.mem_image.mpr ⟨t⁻¹,h,inv_inv t⟩)

end LocalDensityMass.Quadratic
