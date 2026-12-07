import LocalDensityMass.Foundations.GroupSchemes.SupportedGroupRange

/-! Faithful whole-coordinate detection of a supported product range, using
generator preimages and an explicit proved generated subgroup. -/
noncomputable section
namespace LocalDensityMass.SupportedGroup
variable {I G H T : Type*} {J : I → Type*}
  [Group G] [Group H] [Group T] [∀ i, Group (J i)]

/-- Exact supported generator lifts plus whole target generation recover every
supported point. Neither commutativity nor a split source is assumed. -/
theorem supported_mem_range_of_generators (φ : G →* H) (e : H ≃* ((j : I) → J j))
    (i : I) (τ : J i →* T) (hτ : Function.Injective τ) (s : Set T)
    (hs : Subgroup.closure s = ⊤)
    (hlift : ∀ t ∈ s, ∃ g : G, τ (e (φ g) i) = t ∧ ∀ j, j ≠ i → e (φ g) j = 1)
    (z : H) (hz : ∀ j, j ≠ i → e z j = 1) : z ∈ φ.range := by
  let S := φ.range ⊓ supportedSubgroup e i
  let f := τ.comp ((coordinateHom e i).comp S.subtype)
  have hrange : Subgroup.closure s ≤ f.range := by
    apply (Subgroup.closure_le _).mpr
    intro t ht
    obtain ⟨g,hg,hother⟩ := hlift t ht
    exact ⟨⟨φ g,⟨⟨g,rfl⟩,hother⟩⟩,hg⟩
  have hmem : τ (e z i) ∈ f.range := hrange (hs.symm ▸ Subgroup.mem_top _)
  obtain ⟨a,ha⟩ := hmem
  have heq : a.val = z := by
    apply e.injective
    funext j
    by_cases hj : j = i
    · subst j
      exact hτ ha
    · exact (a.property.2 j hj).trans (hz j hj).symm
  exact heq ▸ a.property.1

end LocalDensityMass.SupportedGroup
