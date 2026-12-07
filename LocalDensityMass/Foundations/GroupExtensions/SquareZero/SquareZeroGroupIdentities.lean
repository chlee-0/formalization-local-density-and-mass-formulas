import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-! The group identities in Conrad B.2.5, with its order of multiplication and signs. -/

namespace LocalDensityMass.Foundations.ConradB35

section
variable {H G : Type*} [Group H] [Group G]

/-- Conrad's defect of a scheme lift at two points. -/
def defect (f : H → G) (x y : H) : G := f (x * y) * (f y)⁻¹ * (f x)⁻¹

/-- Associativity gives the ordered identity before using kernel commutativity. -/
theorem defect_associativity (f : H → G) (x y z : H) :
    f x * defect f y z * (f x)⁻¹ =
      (defect f x (y * z))⁻¹ * defect f (x * y) z * defect f x y := by
  simp only [defect, mul_assoc]
  group

/-- Replacing `f` by the left translate `m · f` changes its defect by
`m(xy) · c_f(x,y) · (Ad(f(x))(m(y)))⁻¹ · m(x)⁻¹`. -/
theorem defect_translate (f m : H → G) (x y : H) :
    defect (fun h => m h * f h) x y =
      m (x * y) * defect f x y * (f x * m y * (f x)⁻¹)⁻¹ * (m x)⁻¹ := by
  unfold defect
  group

/-- The left multiplier produced by conjugating a lift by a constant point. -/
theorem conjugate_eq_translate (f : G) (m : G) :
    m * f * m⁻¹ = (m * (f * m * f⁻¹)⁻¹) * f := by
  group

/-- The element comparing two homomorphisms is a crossed homomorphism. -/
theorem difference_mul (f g : H → G)
    (hf : ∀ x y, f (x * y) = f x * f y) (hg : ∀ x y, g (x * y) = g x * g y)
    (x y : H) :
    g (x * y) * (f (x * y))⁻¹ =
      (g x * (f x)⁻¹) * (f x * (g y * (f y)⁻¹) * (f x)⁻¹) := by
  rw [hf, hg]
  group

theorem cocycle_product_eq_one {a b c d : G} (h : a = c⁻¹ * b * d)
    (hdb : Commute d b) (hdc : Commute d c) :
    a * b⁻¹ * c * d⁻¹ = 1 := by
  rw [h, mul_assoc (c⁻¹ * b) d b⁻¹, hdb.inv_right.eq,
    ← mul_assoc (c⁻¹ * b) b⁻¹ d, mul_assoc (c⁻¹ * b * b⁻¹) d c, hdc.eq]
  group

theorem correction_product_eq_one {a b c d : G} (h : c = a * b⁻¹ * d)
    (hba : Commute b a) (hda : Commute d a) :
    b * c * a⁻¹ * d⁻¹ = 1 := by
  rw [h, ← mul_assoc b (a * b⁻¹) d, ← mul_assoc b a b⁻¹, hba.eq,
    mul_assoc (a * b * b⁻¹) d a⁻¹, hda.inv_right.eq]
  group

theorem defect_product_cancel (p q : G) : p * q * q⁻¹ * p⁻¹ = 1 := by
  rw [mul_assoc p q q⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]

theorem conjugate_one (p : G) : p * 1 * p⁻¹ = 1 := by
  rw [mul_one, mul_inv_cancel]

theorem conjugate_of_leftQuotient {f g p : G}
    (h : g * f⁻¹ = p⁻¹ * (f * p * f⁻¹)) : g = p⁻¹ * f * (p⁻¹)⁻¹ := by
  calc
    g = (g * f⁻¹) * f := by group
    _ = p⁻¹ * f * (p⁻¹)⁻¹ := by rw [h]; group

theorem multiplicative_of_defect_eq_one (f : H → G) (x y : H)
    (h : defect f x y = 1) : f (x * y) = f x * f y := by
  simpa [defect, mul_assoc] using congrArg (fun g => g * (f x * f y)) h

theorem one_of_at_identity (f : H → G) (h : f (1 * 1) = f 1 * f 1) : f 1 = 1 := by
  apply mul_left_cancel (a := f 1)
  simpa only [mul_one, one_mul] using h.symm

end
end LocalDensityMass.Foundations.ConradB35
