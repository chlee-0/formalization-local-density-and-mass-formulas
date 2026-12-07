import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-! # The twisted defect of a section of an extension (background for Milne 17.61)

Let `π : E →* D` be a group homomorphism whose kernel contains the image of an additive group `M`
under `ι : Multiplicative M →* E`, and let `D` act on `M` (`DistribMulAction`) so that a
set-theoretic section `σ` of `π` conjugates `ι(M)` through the action:
`σ x * ι a * (σ x)⁻¹ = ι (x • a)` (for `Ga_χ`: `x • a = χ(x) a`). A defect `c` of `σ` is a
function with `σ x * σ y = ι (c x y) * σ (x y)`.

* `defect_cocycle`: if `ι` is injective, `x • c y z - c (x y) z + c x (y z) - c x y = 0`,
  the signed cocycle law of `coboundaryTwo` (two-cocycle calculation, pointwise two-cocycle theorem).
* `exists_defect`: a defect exists when `ker π ⊆ ι(M)`.
* `correctedSection`: if `c x y = x • q y - q (x y) + q x` (the coboundary shape of two-cocycle calculation/pointwise two-cocycle theorem),
  then `x ↦ ι (-q x) * σ x` is a group homomorphism `D →* E` and a section of `π`.
* `defect_eq_zero_of_map_mul`: a multiplicative section has zero defect.
* `defect_cocycle_char`: the cocycle law for `Ga_χ` with `χ : D →* A`.

No commutativity of `E`, finiteness, or field hypothesis is used.
-/

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

variable {E D M : Type*} [Group E] [Group D] [AddCommGroup M] [DistribMulAction D M]

/-- The kernel inclusion written additively. -/
def kerIncl (ι : Multiplicative M →* E) (a : M) : E := ι (Multiplicative.ofAdd a)

theorem kerIncl_add (ι : Multiplicative M →* E) (a b : M) :
    kerIncl ι (a + b) = kerIncl ι a * kerIncl ι b := by
  simp [kerIncl, ofAdd_add]

theorem kerIncl_zero (ι : Multiplicative M →* E) : kerIncl ι 0 = 1 := by
  simp [kerIncl]

theorem kerIncl_injective {ι : Multiplicative M →* E} (hι : Function.Injective ι) :
    Function.Injective (kerIncl ι) :=
  fun _ _ h => Multiplicative.ofAdd.injective (hι h)

section Defect

variable (ι : Multiplicative M →* E) (σ : D → E) (c : D → D → M)

omit [Group D] [DistribMulAction D M] in
/-- Conjugation by the section through an arbitrary function `act`, moved past the kernel. -/
private theorem section_mul_kerIncl_gen (act : D → M → M)
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (act x a)) (x : D) (a : M) :
    σ x * kerIncl ι a = kerIncl ι (act x a) * σ x := by
  rw [← hconj x a]
  group

omit [DistribMulAction D M] in
/-- The cocycle law for an arbitrary conjugation function `act` (no action axioms needed). -/
private theorem defect_cocycle_gen (act : D → M → M) (hι : Function.Injective ι)
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (act x a))
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y)) (x y z : D) :
    act x (c y z) - c (x * y) z + c x (y * z) - c x y = 0 := by
  have h1 : σ x * σ y * σ z = kerIncl ι (c x y + c (x * y) z) * σ (x * y * z) := by
    rw [hc x y, mul_assoc, hc (x * y) z, ← mul_assoc, kerIncl_add]
  have h2 : σ x * (σ y * σ z) = kerIncl ι (act x (c y z) + c x (y * z)) * σ (x * (y * z)) := by
    rw [hc y z, ← mul_assoc, section_mul_kerIncl_gen ι σ act hconj, mul_assoc, hc x (y * z),
      ← mul_assoc, kerIncl_add]
  rw [mul_assoc, h2, mul_assoc x] at h1
  have hs := kerIncl_injective hι (mul_right_cancel h1)
  have e : act x (c y z) - c (x * y) z + c x (y * z) - c x y =
      (act x (c y z) + c x (y * z)) - (c x y + c (x * y) z) := by abel
  rw [e, hs, sub_self]

/-- Conjugation by the section, moved past the kernel element. -/
theorem section_mul_kerIncl
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (x • a)) (x : D) (a : M) :
    σ x * kerIncl ι a = kerIncl ι (x • a) * σ x :=
  section_mul_kerIncl_gen ι σ (fun x a => x • a) hconj x a

/-- **The twisted defect is a 2-cocycle** (signs as in `coboundaryTwo`). -/
theorem defect_cocycle (hι : Function.Injective ι)
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (x • a))
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y)) (x y z : D) :
    x • c y z - c (x * y) z + c x (y * z) - c x y = 0 :=
  defect_cocycle_gen ι σ c (fun x a => x • a) hι hconj hc x y z

omit [DistribMulAction D M] in
/-- A defect exists when the kernel of `π` lies in `ι(M)`. -/
theorem exists_defect (π : E →* D) (hσ : ∀ x, π (σ x) = x)
    (hker : ∀ e, π e = 1 → ∃ a, kerIncl ι a = e) :
    ∃ c : D → D → M, ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y) := by
  have h : ∀ x y, ∃ a, kerIncl ι a = σ x * σ y * (σ (x * y))⁻¹ := fun x y =>
    hker _ (by rw [map_mul, map_mul, map_inv, hσ, hσ, hσ, mul_inv_cancel])
  choose c hc using h
  exact ⟨c, fun x y => by rw [hc x y, inv_mul_cancel_right]⟩

omit [DistribMulAction D M] in
/-- A multiplicative section has zero defect. -/
theorem defect_eq_zero_of_map_mul (hι : Function.Injective ι)
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y))
    (hmul : ∀ x y, σ (x * y) = σ x * σ y) (x y : D) : c x y = 0 := by
  apply kerIncl_injective hι
  have h := hc x y
  rw [hmul] at h
  rw [kerIncl_zero]
  exact (mul_eq_right.mp h.symm)

/-- The corrected section `x ↦ ι (-q x) * σ x`. -/
def correctedSectionFun (q : D → M) (x : D) : E := kerIncl ι (-q x) * σ x

theorem correctedSectionFun_mul
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (x • a))
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y))
    (q : D → M) (hq : ∀ x y, c x y = x • q y - q (x * y) + q x) (x y : D) :
    correctedSectionFun ι σ q (x * y) =
      correctedSectionFun ι σ q x * correctedSectionFun ι σ q y := by
  simp only [correctedSectionFun]
  rw [mul_assoc, ← mul_assoc (σ x), section_mul_kerIncl ι σ hconj, mul_assoc, hc x y,
    ← mul_assoc, ← mul_assoc, ← kerIncl_add, ← kerIncl_add, hq x y, smul_neg]
  congr 2
  abel

/-- **Corrected section.** If the defect is the coboundary of `q`, then
`x ↦ ι (-q x) * σ x` is a group homomorphism. -/
def correctedSection
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (x • a))
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y))
    (q : D → M) (hq : ∀ x y, c x y = x • q y - q (x * y) + q x) : D →* E :=
  MonoidHom.mk' (correctedSectionFun ι σ q) (correctedSectionFun_mul ι σ c hconj hc q hq)

theorem correctedSection_apply
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (x • a))
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y))
    (q : D → M) (hq : ∀ x y, c x y = x • q y - q (x * y) + q x) (x : D) :
    correctedSection ι σ c hconj hc q hq x = kerIncl ι (-q x) * σ x := rfl

/-- The corrected section is still a section. -/
theorem correctedSection_section (π : E →* D) (hπι : ∀ a, π (kerIncl ι a) = 1)
    (hσ : ∀ x, π (σ x) = x)
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (x • a))
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y))
    (q : D → M) (hq : ∀ x y, c x y = x • q y - q (x * y) + q x) (x : D) :
    π (correctedSection ι σ c hconj hc q hq x) = x := by
  rw [correctedSection_apply, map_mul, hπι, hσ, one_mul]

end Defect

section Character

variable {A : Type*} [CommRing A] (χ : D →* A) (ι : Multiplicative A →* E) (σ : D → E)
  (c : D → D → A)

/-- **`Ga_χ` form of the cocycle law.** -/
theorem defect_cocycle_char (hι : Function.Injective ι)
    (hconj : ∀ x a, σ x * kerIncl ι a * (σ x)⁻¹ = kerIncl ι (χ x * a))
    (hc : ∀ x y, σ x * σ y = kerIncl ι (c x y) * σ (x * y)) (x y z : D) :
    χ x * c y z - c (x * y) z + c x (y * z) - c x y = 0 := by
  exact defect_cocycle_gen ι σ c (fun x a => χ x * a) hι hconj hc x y z

end Character


end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
