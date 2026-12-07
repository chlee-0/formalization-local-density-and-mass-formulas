import LocalDensityMass.Geometry.Components.RationalDescent.RationalFiniteFrobeniusFixed

/-! Exact correction equation for a fixed target fibre. This proves the
obstruction criterion, not Lang surjectivity for the geometric kernel. -/
noncomputable section
namespace LocalDensityMass.LangPointCorrection
universe u
variable {G H : Type u} [Group G] [Group H]

/-- Lang expression with the left automorphism. -/
def lang (a : MulAut G) (x : G) : G := x⁻¹ * a x

/-- A fixed quotient fibre has its correction defect in the same kernel. -/
def defect (f : G →* H) (a : MulAut G) (b : MulAut H)
    (he : ∀ x, f (a x) = b (f x)) (g : G) (hg : b (f g) = f g) : f.ker :=
  ⟨g * (a g)⁻¹, by
    change f (g * (a g)⁻¹) = 1
    rw [map_mul, map_inv, he, hg, mul_inv_cancel]⟩

/-- Kernel corrections preserve the entire target value. -/
theorem correction_value (f : G →* H) (k : f.ker) (g : G) : f (k.val * g) = f g := by
  rw [map_mul, show f k.val = 1 from k.property, one_mul]

/-- Exact noncommutative correction order: k⁻¹ F(k)=g F(g)⁻¹. -/
theorem correction_fixed_iff (a : MulAut G) (k g : G) :
    a (k * g) = k * g ↔ lang a k = g * (a g)⁻¹ := by
  rw [a.map_mul]
  symm
  rw [lang, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]

/-- Whole fixed lift in a given fibre iff the kernel solves its Lang defect. -/
theorem fixed_lift_iff (f : G →* H) (a : MulAut G) (g : G) :
    (∃ x : G, f x = f g ∧ a x = x) ↔
      ∃ k : f.ker, lang a k.val = g * (a g)⁻¹ := by
  constructor
  · rintro ⟨x,hx,hfix⟩
    let k : f.ker := ⟨x * g⁻¹, by
      change f (x * g⁻¹) = 1
      rw [map_mul, map_inv, hx, mul_inv_cancel]⟩
    refine ⟨k, (correction_fixed_iff a k.val g).mp ?_⟩
    simpa only [k, mul_assoc, inv_mul_cancel, mul_one] using hfix
  · rintro ⟨k,hk⟩
    exact ⟨k.val * g, correction_value f k g, (correction_fixed_iff a k.val g).mpr hk⟩

/-- The automorphism preserves the same geometric kernel in both directions. -/
def kernelActor (f : G →* H) (a : MulAut G) (b : MulAut H)
    (he : ∀ x, f (a x) = b (f x)) : MulAut f.ker where
  toFun k := ⟨a k.val, by change f (a k.val) = 1; rw [he, show f k.val = 1 from k.property, b.map_one]⟩
  invFun k := ⟨a.symm k.val, by
    apply b.injective
    have h := he (a.symm k.val)
    rw [a.apply_symm_apply, show f k.val = 1 from k.property] at h
    exact h.symm.trans b.map_one.symm⟩
  left_inv k := Subtype.ext (a.symm_apply_apply k.val)
  right_inv k := Subtype.ext (a.apply_symm_apply k.val)
  map_mul' k l := Subtype.ext (a.map_mul k.val l.val)

/-- Standard Lang map of the kernel actor, with entire ambient values. -/
def kernelLang (f : G →* H) (a : MulAut G) (b : MulAut H)
    (he : ∀ x, f (a x) = b (f x)) (k : f.ker) : f.ker :=
  k⁻¹ * kernelActor f a b he k

theorem kernelLang_val (f : G →* H) (a : MulAut G) (b : MulAut H)
    (he : ∀ x, f (a x) = b (f x)) (k : f.ker) :
    (kernelLang f a b he k).val = lang a k.val := rfl
end LocalDensityMass.LangPointCorrection
