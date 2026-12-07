import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts

/-! One denominator annihilates the entire generic-fibre kernel.
The resulting principal localization is scalar-torsion-free, not claimed flat. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.UniformGenericTorsion
variable (B : Type*) [CommRing B] [IsDomain B]
  (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]
  (R : Type*) [CommRing R] [Algebra B R]

/-- The product of finitely many nonzero scalar annihilators kills all directions. -/
theorem finite_annihilator (s : Finset R)
    (hgen : ∀ r ∈ s, ∃ a : B, a ≠ 0 ∧ a • r = 0) :
    ∃ a : B, a ≠ 0 ∧ ∀ r ∈ s, a • r = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert r s hr ih =>
    obtain ⟨a,ha,har⟩ := hgen r (Finset.mem_insert_self _ _)
    obtain ⟨b,hb,hbs⟩ := ih (fun t ht => hgen t (Finset.mem_insert_of_mem ht))
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with hrt | hts
    · subst t
      rw [mul_comm a b,mul_smul,har,smul_zero]
    · rw [mul_smul,hbs t hts,smul_zero]

/-- Finite generators of the ideal provide ONE scalar for all its elements. -/
theorem exists_annihilator [IsNoetherianRing R] :
    ∃ a : B, a ≠ 0 ∧ ∀ r : R, FlatClosure.genericMap B F R r = 0 → a • r = 0 := by
  classical
  let I := FlatClosure.ideal B F R
  obtain ⟨s,hs⟩ := (IsNoetherian.noetherian I)
  have hgen : ∀ r ∈ s, ∃ a : B, a ≠ 0 ∧ a • r = 0 := by
    intro r hr
    apply (FlatClosure.mem_ideal_iff B F R r).mp
    change r ∈ I
    rw [← hs]
    exact Submodule.subset_span hr
  have hfin := finite_annihilator B R s hgen
  obtain ⟨a,ha,has⟩ := hfin
  let z : R →ₗ[R] R := LinearMap.lsmul R R (algebraMap B R a)
  have hi : I ≤ z.ker := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro r hr
    change algebraMap B R a * r = 0
    exact (Algebra.smul_def a r).symm ▸ has r hr
  refine ⟨a,ha,?_⟩
  intro r hr
  have hz := hi (show r ∈ I from hr)
  change algebraMap B R a * r = 0 at hz
  simpa only [Algebra.smul_def] using hz

include F in
/-- Exact kernel criterion turns the same uniform scalar into an all-torsion bound. -/
theorem exists_torsion_annihilator [IsNoetherianRing R] :
    ∃ a : B, a ≠ 0 ∧ ∀ r : R, (∃ b : B, b ≠ 0 ∧ b • r = 0) → a • r = 0 := by
  obtain ⟨a,ha,h⟩ := exists_annihilator B F R
  exact ⟨a,ha,fun r hr => h r ((FlatClosure.mem_ideal_iff B F R r).mpr hr)⟩

/-- Uniform annihilation removes all scalar torsion in the principal localization. -/
theorem localization_torsionFree (a : B)
    (h : ∀ r : R, (∃ b : B, b ≠ 0 ∧ b • r = 0) → a • r = 0)
    (S : Type*) [CommRing S] [Algebra R S] [Algebra B S] [IsScalarTower B R S]
    [IsLocalization.Away (algebraMap B R a) S] : Module.IsTorsionFree B S := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro b z hz
  by_cases hb : b = 0
  · exact Or.inl hb
  right
  obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap B R a)) z
  have he : b • IsLocalization.mk' S r s =
      IsLocalization.mk' S (algebraMap B R b * r) s := by
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply B R S,
      ← IsLocalization.mk'_one (M := Submonoid.powers (algebraMap B R a)) S (algebraMap B R b),
      ← IsLocalization.mk'_mul]
    simp only [one_mul]
  rw [he,IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨c,hc⟩ := hz
  have ht : b • (c.val*r) = 0 := by
    simpa only [Algebra.smul_def,mul_left_comm] using hc
  have ha := h (c.val*r) ⟨b,hb,ht⟩
  apply (IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers (algebraMap B R a)) (S := S) r s).mpr
  refine ⟨⟨algebraMap B R a,by exact ⟨1,by simp⟩⟩ * c,?_⟩
  simpa only [Submonoid.coe_mul,Algebra.smul_def,mul_assoc] using ha

/-- In particular, the literal canonical principal localization has no scalar torsion. -/
theorem away_torsionFree (a : B)
    (h : ∀ r : R, (∃ b : B, b ≠ 0 ∧ b • r = 0) → a • r = 0) :
    Module.IsTorsionFree B (Localization.Away (algebraMap B R a)) :=
  localization_torsionFree B R a h _

/-- Finite type over a Noetherian domain constructs the uniform denominator. -/
theorem finiteType_denominator [IsNoetherianRing B] [Algebra.FiniteType B R] :
    ∃ a : B, a ≠ 0 ∧
      (∀ r : R, FlatClosure.genericMap B F R r = 0 → a • r = 0) ∧
      Module.IsTorsionFree B (Localization.Away (algebraMap B R a)) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing B R
  obtain ⟨a,ha,h⟩ := exists_annihilator B F R
  exact ⟨a,ha,h,away_torsionFree B R a (fun r hr => h r
    ((FlatClosure.mem_ideal_iff B F R r).mpr hr))⟩
end LocalDensityMass.UniformGenericTorsion
