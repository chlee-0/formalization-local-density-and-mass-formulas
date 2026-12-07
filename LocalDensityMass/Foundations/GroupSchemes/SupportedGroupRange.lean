import LocalDensityMass.Geometry.Residual.SymplecticGeneration

/-! Detect the product group image while preserving every other
coordinate, from lifted symplectic generators and faithful comparison. -/
noncomputable section
namespace LocalDensityMass.SupportedGroup
variable {I G H : Type*} {J : I → Type*} [Group G] [Group H] [∀ i, Group (J i)]

/-- Coordinate projection of a true all-index product group equivalence. -/
def coordinateHom (e : H ≃* ((i : I) → J i)) (i : I) : H →* J i where
  toFun g := e g i
  map_one' := congrFun e.map_one i
  map_mul' g h := congrFun (e.map_mul g h) i

/-- Subgroup of points supported at one index. All other coordinates stay one. -/
def supportedSubgroup (e : H ≃* ((i : I) → J i)) (i : I) : Subgroup H where
  carrier := {g | ∀ j, j ≠ i → e g j = 1}
  one_mem' j _ := congrFun e.map_one j
  mul_mem' {g h} hg hh j hj := by
    rw [e.map_mul]
    exact (congrArg₂ (· * ·) (hg j hj) (hh j hj)).trans (one_mul 1)
  inv_mem' {g} hg j hj := by
    rw [e.map_inv]
    exact (congrArg Inv.inv (hg j hj)).trans inv_one

/-- Lifted generators in the source range, with all other coordinates one,
prove the full supported target is in that range. Generation is proved internally. -/
theorem supported_mem_range
    {K W : Type*} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (B : LinearMap.BilinForm K W) (hB : B.IsAlt)
    (hN : B.Nondegenerate) (φ : G →* H) (e : H ≃* ((j : I) → J j)) (i : I)
    (τ : J i →* LocalDensityMass.Quadratic.polarIsometryGroup B) (hτ : Function.Injective τ)
    (hlift : ∀ (v : W) (c : K), ∃ g : G,
      τ (e (φ g) i) = LocalDensityMass.Quadratic.polarTransvection B hB v c ∧
      ∀ j, j ≠ i → e (φ g) j = 1)
    (z : H) (hz : ∀ j, j ≠ i → e z j = 1) : z ∈ φ.range := by
  let S := φ.range ⊓ supportedSubgroup e i
  let f := τ.comp ((coordinateHom e i).comp S.subtype)
  have hrange : LocalDensityMass.Quadratic.transvectionSubgroup B hB ≤ f.range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨v,c⟩,rfl⟩
    obtain ⟨g,hg,hother⟩ := hlift v c
    refine ⟨⟨φ g,⟨⟨g,rfl⟩,hother⟩⟩,?_⟩
    exact hg
  have hgen := LocalDensityMass.Quadratic.transvectionSubgroup_eq_top B hB hN
  have hmem : τ (e z i) ∈ f.range := hrange (hgen.symm ▸ Subgroup.mem_top _)
  obtain ⟨a,ha⟩ := hmem
  have heq : a.val = z := by
    apply e.injective
    funext j
    by_cases hj : j = i
    · subst j
      exact hτ ha
    · exact (a.property.2 j hj).trans (hz j hj).symm
  exact heq ▸ a.property.1

/-- Finite supported assembly uses ordered group multiplication, without assuming
that the target group is commutative. Zero/empty support is retained. -/
theorem finite_supported_mem_range (φ : G →* H) (e : H ≃* ((j : I) → J j)) (s : Finset I) :
    (∀ i ∈ s, ∀ z : H, (∀ j, j ≠ i → e z j = 1) → z ∈ φ.range) →
    ∀ z : H, (∀ j, j ∉ s → e z j = 1) → z ∈ φ.range := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ z hz
    have he : z = 1 := by
      apply e.injective
      funext j
      exact (hz j (Finset.notMem_empty j)).trans (congrFun e.map_one j).symm
    exact he ▸ φ.range.one_mem
  | @insert i s hi ih =>
    intro hf z hz
    let t := e.symm (Pi.mulSingle i (e z i))
    have ht : e t = Pi.mulSingle i (e z i) := e.apply_symm_apply _
    have htm : t ∈ φ.range := hf i (Finset.mem_insert_self _ _) t (by
      intro j hj
      rw [ht]
      exact Pi.mulSingle_eq_of_ne hj _)
    have hr : t⁻¹*z ∈ φ.range := by
      apply ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      intro j hj
      rw [e.map_mul,e.map_inv,ht]
      change (Pi.mulSingle i (e z i) j)⁻¹ * e z j = 1
      by_cases hji : j = i
      · subst j
        rw [Pi.mulSingle_eq_same,inv_mul_cancel]
      · rw [Pi.mulSingle_eq_of_ne hji,inv_one,one_mul]
        exact hz j (by simp [hj,hji])
    have hm := φ.range.mul_mem htm hr
    simpa only [mul_inv_cancel_left] using hm

end LocalDensityMass.SupportedGroup

