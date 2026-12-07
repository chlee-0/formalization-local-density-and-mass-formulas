import LocalDensityMass.Geometry.Residual.OddResidualNormalUnipotence

/-! Symplectic groups over algebraically closed characteristic-two
fields have no nontrivial finite quotient. The proof uses the same transvections, scalar conjugation, and their proved generation. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K W C : Type*} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  (B : LinearMap.BilinForm K W) (hB : B.IsAlt) [Group C]

include hB in
theorem polarTransvection_add (v : W) (a b : K) :
    polarTransvection B hB v (a+b) = polarTransvection B hB v a * polarTransvection B hB v b := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change x+((a+b)*B x v) • v =
    (x+(b*B x v) • v)+(a*B (x+(b*B x v) • v) v) • v
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hB.self_eq_zero,smul_eq_mul,mul_zero,add_zero]
  rw [add_mul,add_smul]
  abel

theorem polarTransvection_zero (v : W) : polarTransvection B hB v 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change x+(0*B x v) • v = x
  simp

theorem polarTransvection_zero_vector (c : K) : polarTransvection B hB 0 c = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change x+(c*B x 0) • (0 : W) = x
  simp

theorem polarTransvection_smul (v : W) (a c : K) :
    polarTransvection B hB (a • v) c = polarTransvection B hB v (a^2*c) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  simp only [polarTransvection_apply,map_smul,smul_eq_mul,smul_smul]
  congr 2
  ring

/-- Both inverse actions and the whole bilinear form give conjugation by every isometry. This is an equality of group elements. -/
theorem polarTransvection_conjugate (g : polarIsometryGroup B) (v : W) (c : K) :
    g * polarTransvection B hB v c * g⁻¹ = polarTransvection B hB (g.val v) c := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change g.val (g.val.symm x+(c*B (g.val.symm x) v) • v) =
    x+(c*B x (g.val v)) • g.val v
  have hp := g.property (g.val.symm x) v
  rw [g.val.apply_symm_apply] at hp
  rw [map_add,map_smul,g.val.apply_symm_apply,hp]

include hB in
/-- Finiteness of the target forces a nonzero parameter into the
kernel of each additive transvection family, over any infinite field. -/
theorem finite_quotient_transvection_kernel [Infinite K] [Finite C]
    (φ : polarIsometryGroup B →* C) (v : W) :
    ∃ c : K, c ≠ 0 ∧ φ (polarTransvection B hB v c) = 1 := by
  have hn : ¬Function.Injective (fun c => φ (polarTransvection B hB v c)) := by
    intro hi
    letI : Finite K := Finite.of_injective _ hi
    exact not_finite K
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨a-b,sub_ne_zero.mpr hne,?_⟩
  have h : φ (polarTransvection B hB v (a-b)) * φ (polarTransvection B hB v b) =
      1 * φ (polarTransvection B hB v b) := by
    rw [one_mul,← map_mul,← polarTransvection_add,sub_add_cancel,hab]
  exact mul_right_cancel h

include hB in
/-- Nonzero-vector transitivity transports one nonzero kernel
parameter to every parameter by geometric square roots and conjugation. -/
theorem finite_quotient_transvection_eq_one [IsAlgClosed K] [Finite C]
    (hN : B.Nondegenerate) (φ : polarIsometryGroup B →* C) (v : W) (d : K) :
    φ (polarTransvection B hB v d) = 1 := by
  by_cases hv : v = 0
  · rw [hv,polarTransvection_zero_vector,map_one]
  by_cases hd : d = 0
  · rw [hd,polarTransvection_zero,map_one]
  obtain ⟨c,hc,hφ⟩ := finite_quotient_transvection_kernel B hB φ v
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (d*c⁻¹) (by decide : 0 < 2)
  have ha0 : a ≠ 0 := by
    intro h
    have hz : d*c⁻¹ = 0 := by rw [← ha,h,zero_pow (by decide : 2 ≠ 0)]
    exact (mul_ne_zero hd (inv_ne_zero hc)) hz
  obtain ⟨g,_,hg⟩ := transvectionSubgroup_transitive B hB hN v (a • v) hv (smul_ne_zero ha0 hv)
  have he : a^2*c = d := by rw [ha]; field_simp
  have h := congrArg φ (polarTransvection_conjugate B hB g v c)
  rw [hg,polarTransvection_smul,he,map_mul,map_mul,map_inv,hφ,mul_one,mul_inv_cancel] at h
  exact h.symm

include hB in
/-- No finite quotient of the same symplectic group over a closed
field is nontrivial. Dimension zero is handled by the proved generation. -/
theorem symplectic_finite_quotient_eq_one [IsAlgClosed K] [Finite C] [Module.Finite K W]
    (hN : B.Nondegenerate) (φ : polarIsometryGroup B →* C) : ∀ g, φ g = 1 := by
  have hle : transvectionSubgroup B hB ≤ φ.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨v,c⟩,rfl⟩
    exact finite_quotient_transvection_eq_one B hB hN φ v c
  intro g
  apply hle
  rw [transvectionSubgroup_eq_top B hB hN]
  trivial

end LocalDensityMass.Quadratic
