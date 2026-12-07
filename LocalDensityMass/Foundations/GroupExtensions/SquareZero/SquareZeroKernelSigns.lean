import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Subgroup.Defs

/-! Signed cochains evaluated in the ambient group of a reduction kernel. -/

namespace LocalDensityMass.Foundations.ConradB35

variable {W G : Type*} [AddGroup W] [Group G] {S : Subgroup G}

/-- Addition of cochains corresponds to multiplication of the corresponding points. -/
theorem cochainValue_add (e : Multiplicative W ≃* S) (a b : W) :
    (e (Multiplicative.ofAdd (a + b))).val =
      (e (Multiplicative.ofAdd a)).val * (e (Multiplicative.ofAdd b)).val := by
  let φ : Multiplicative W →* G := S.subtype.comp e.toMonoidHom
  change φ (Multiplicative.ofAdd (a + b)) =
    φ (Multiplicative.ofAdd a) * φ (Multiplicative.ofAdd b)
  rw [_root_.ofAdd_add, map_mul]

/-- Subtraction of cochains uses inversion in the ambient point group. -/
theorem cochainValue_sub (e : Multiplicative W ≃* S) (a b : W) :
    (e (Multiplicative.ofAdd (a - b))).val =
      (e (Multiplicative.ofAdd a)).val * (e (Multiplicative.ofAdd b)).val⁻¹ := by
  let φ : Multiplicative W →* G := S.subtype.comp e.toMonoidHom
  change φ (Multiplicative.ofAdd (a - b)) =
    φ (Multiplicative.ofAdd a) * (φ (Multiplicative.ofAdd b))⁻¹
  rw [sub_eq_add_neg, _root_.ofAdd_add, _root_.ofAdd_neg, map_mul, map_inv]

end LocalDensityMass.Foundations.ConradB35
