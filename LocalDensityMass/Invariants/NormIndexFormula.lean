import LocalDensityMass.Foundations.FiniteGroups.FiniteLengthCard
import LocalDensityMass.Foundations.GroupSchemes.SquareApproximation
import LocalDensityMass.Invariants.CanonicalInvariants
import LocalDensityMass.Lattice.LatticeIdeals
import LocalDensityMass.Foundations.FlatDescent.ResidueScalars
import Mathlib.GroupTheory.Index

/-! Explicit intrinsic norm index by counting the norm image of the
canonical quotient (`eq:norm-congruence-index`). -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "q" => Nat.card κ
local notation "ν" => L.canonicalNormExponent π D.uniformizer_irreducible
local notation "ω" => L.canonicalWeightExponent π D.uniformizer_irreducible

theorem card_quotient_uniformizer_pow (k : ℕ) :
    Nat.card (A ⧸ Ideal.span {π ^ k}) = q ^ k := by
  letI := D.quotient_finite k
  have hl : Module.length A (A ⧸ Ideal.span {π ^ k}) = (k : ℕ∞) := by
    have h := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := A) k
    rw [show Ideal.span {π ^ k} = IsLocalRing.maximalIdeal A ^ k by
      rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]]
    exact h
  simpa only [hl, ENat.toNat_natCast] using
    LocalDensityMass.card_eq_card_residue_pow_length D (A ⧸ Ideal.span {π ^ k})

private def rangeEquiv {X Y Z : Type*} (f : X → Y) (g : X → Z)
    (h : ∀ x y, f x = f y ↔ g x = g y) : Set.range f ≃ Set.range g := by
  classical
  let r : Set.range f → Set.range g := fun y =>
    ⟨g y.property.choose, ⟨y.property.choose, rfl⟩⟩
  have hr (x : X) : (r ⟨f x, ⟨x, rfl⟩⟩).val = g x :=
    (h _ _).mp (Classical.choose_spec (show ∃ y, f y = f x from ⟨x, rfl⟩))
  apply Equiv.ofBijective r
  constructor
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ he
    apply Subtype.ext
    apply (h x y).mpr
    simpa only [hr] using congrArg Subtype.val he
  · rintro ⟨_, x, rfl⟩
    refine ⟨⟨f x, ⟨x, rfl⟩⟩, ?_⟩
    exact Subtype.ext (hr x)

private theorem card_range_surjective {X Y : Type*} (f : X → Y)
    (hf : Function.Surjective f) : Nat.card (Set.range f) = Nat.card Y := by
  let t : Set.range f → Y := Subtype.val
  apply Nat.card_eq_of_bijective t
  exact ⟨Subtype.val_injective, fun y => ⟨⟨y, hf y⟩, rfl⟩⟩

private theorem square_dvd_iff (m : ℕ) (x : A) :
    π ^ m ∣ x ^ 2 ↔ π ^ ((m + 1) / 2) ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨j, u, hj⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx
    D.uniformizer_irreducible
  have hi : Ideal.span {x} = Ideal.span {π ^ j} := by
    rw [hj, Ideal.span_singleton_mul_left_unit u.isUnit]
  have hs : Ideal.span {x ^ 2} = Ideal.span {π ^ (j + j)} := by
    rw [hj, mul_pow, Ideal.span_singleton_mul_left_unit (u.isUnit.pow 2), ← pow_mul,
      show j * 2 = j + j by omega]
  rw [← Ideal.span_singleton_le_span_singleton, hs,
    DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible,
    ← Ideal.span_singleton_le_span_singleton, hi,
    DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible]
  omega

private theorem two_dvd_power (m : ℕ) (hm : m ≤ e) : π ^ m ∣ (2 : A) := by
  obtain ⟨a, ha⟩ := pow_dvd_pow π hm
  refine ⟨(D.twoUnit : A) * a, ?_⟩
  rw [D.two_eq, ha]
  ring

private theorem square_fibers (m : ℕ) (hm : m ≤ e) (x y : A) :
    Ideal.Quotient.mk (Ideal.span {π ^ ((m + 1) / 2)}) x =
      Ideal.Quotient.mk (Ideal.span {π ^ ((m + 1) / 2)}) y ↔
    Ideal.Quotient.mk (Ideal.span {π ^ m}) (x ^ 2) =
      Ideal.Quotient.mk (Ideal.span {π ^ m}) (y ^ 2) := by
  rw [Ideal.Quotient.eq, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  have hd : π ^ m ∣ 2 * y * (x - y) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (two_dvd_power D m hm) y) (x - y)
  have he : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  rw [he, dvd_add_left hd, square_dvd_iff D]

theorem card_squares_mod (m : ℕ) (hm : m ≤ e) :
    Nat.card (Set.range (fun t : A => Ideal.Quotient.mk
      (Ideal.span {π ^ m}) (t ^ 2))) = q ^ ((m + 1) / 2) := by
  let f := Ideal.Quotient.mk (Ideal.span {π ^ ((m + 1) / 2)})
  let g := fun t : A => Ideal.Quotient.mk (Ideal.span {π ^ m}) (t ^ 2)
  have hc := Nat.card_congr (rangeEquiv f g (square_fibers D m hm))
  calc
    Nat.card (Set.range g) = Nat.card (Set.range f) := hc.symm
    _ = Nat.card (A ⧸ Ideal.span {π ^ ((m + 1) / 2)}) :=
      card_range_surjective f (Ideal.Quotient.mk_surjective)
    _ = q ^ ((m + 1) / 2) := card_quotient_uniformizer_pow D _

private theorem power_cancel (r v : ℕ) (x : A) :
    π ^ r ∣ π ^ v * x ↔ π ^ (r - v) ∣ x := by
  by_cases hv : v ≤ r
  · have he : v + (r - v) = r := by omega
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero v D.uniformizer_irreducible.ne_zero)
      calc
        π ^ v * x = π ^ r * a := ha
        _ = π ^ v * (π ^ (r - v) * a) := by rw [← mul_assoc, ← pow_add, he]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [ha, ← mul_assoc, ← pow_add, he]
  · have hr : r ≤ v := by omega
    simp only [Nat.sub_eq_zero_of_le hr, pow_zero, one_dvd, iff_true]
    exact (pow_dvd_pow π hr).trans (dvd_mul_right _ _)

private theorem coefficient_fibers (r v : ℕ) (u : Aˣ) (x y : A) :
    Ideal.Quotient.mk (Ideal.span {π ^ r}) ((u : A) * π ^ v * x) =
      Ideal.Quotient.mk (Ideal.span {π ^ r}) ((u : A) * π ^ v * y) ↔
    Ideal.Quotient.mk (Ideal.span {π ^ (r - v)}) x =
      Ideal.Quotient.mk (Ideal.span {π ^ (r - v)}) y := by
  rw [Ideal.Quotient.eq, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton, ← mul_sub, mul_assoc,
    ← Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_mul_left_unit u.isUnit,
    Ideal.span_singleton_le_span_singleton, power_cancel D]

private def reducePow (N s : ℕ) (hs : s ≤ N) :
    (A ⧸ Ideal.span {π ^ N}) →+ A ⧸ Ideal.span {π ^ s} :=
  (Ideal.Quotient.factor
    ((DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible N s).mpr hs)).toAddMonoidHom

private theorem reducePow_surjective (N s : ℕ) (hs : s ≤ N) :
    Function.Surjective (reducePow D N s hs) := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk (Ideal.span {π ^ N}) x, rfl⟩

private theorem reducePow_kernel_card (N s : ℕ) (hs : s ≤ N) :
    Nat.card (reducePow D N s hs).ker = q ^ (N - s) := by
  have hc := AddSubgroup.card_ker_mul_card_of_surjective
    (reducePow_surjective D N s hs)
  rw [card_quotient_uniformizer_pow D, card_quotient_uniformizer_pow D] at hc
  apply mul_right_cancel₀ (pow_ne_zero s (show q ≠ 0 from Nat.card_pos.ne'))
  rw [← pow_add, Nat.sub_add_cancel hs]
  exact hc

private theorem subgroup_card_projection {B C : Type*} [AddCommGroup B]
    [AddCommGroup C] (p : B →+ C) (G : AddSubgroup B) (hk : p.ker ≤ G) :
    Nat.card G = Nat.card p.ker * Nat.card (p.comp G.subtype).range := by
  let f := p.comp G.subtype
  let j : f.ker ≃ p.ker :=
    { toFun x := ⟨x.val.val, x.property⟩
      invFun x := ⟨⟨x.val, hk x.property⟩, x.property⟩
      left_inv x := Subtype.ext (Subtype.ext rfl)
      right_inv x := Subtype.ext rfl }
  calc
    Nat.card G = Nat.card f.ker * Nat.card f.range :=
      (AddSubgroup.card_ker_mul_card_range f).symm
    _ = Nat.card p.ker * Nat.card f.range := by rw [Nat.card_congr j]

private theorem two_ideal (i : ℕ) :
    Ideal.span {2 * π ^ i} = Ideal.span {π ^ (e + i)} := by
  rw [D.two_eq, mul_assoc, ← pow_add,
    Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]

/-- Count the image of the norm group modulo a uniformizer power. -/
theorem normGroup_quotient_card (S : Submodule A (Fin n → A)) (N v w : ℕ)
    (a : A) (ha : L.IsNormGenerator S a) (ha0 : a ≠ 0)
    (hval : IsDiscreteValuationRing.addVal A a = (v : ℕ∞))
    (hweight : L.weightIdeal S π = Ideal.span {π ^ w}) (hwv : w ≤ e + v) :
    Nat.card ((L.normGroup S).map
      (Ideal.Quotient.mk (Ideal.span {π ^ N})).toAddMonoidHom) =
      q ^ ((N - w) + ((min w N - v) + 1) / 2) := by
  let s := min w N
  let G := (L.normGroup S).map
    (Ideal.Quotient.mk (Ideal.span {π ^ N})).toAddMonoidHom
  let p := reducePow D N s (min_le_right w N)
  have hsW : s ≤ w := min_le_left w N
  have hdec := L.normGroupDecomposition_of_generator S D ha
  have hwzero (b : A) (hb : b ∈ L.weightIdeal S π) :
      Ideal.Quotient.mk (Ideal.span {π ^ s}) b = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply ((DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible w s).mpr hsW)
    rwa [← hweight]
  have hk : p.ker ≤ G := by
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (Ideal.span {π ^ s}) x = 0 at hz
    by_cases hw : w ≤ N
    · have hs : s = w := min_eq_left hw
      have hx : x ∈ L.weightIdeal S π := by
        rw [hweight]
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [hs] at hz
        exact hz
      exact ⟨x, L.weightIdeal_le_normGroup S π hx, rfl⟩
    · have hs : s = N := min_eq_right (by omega)
      have hx : Ideal.Quotient.mk (Ideal.span {π ^ N}) x = 0 := by
        rw [hs] at hz
        exact hz
      rw [hx]
      exact G.zero_mem
  let g := fun t : A => Ideal.Quotient.mk (Ideal.span {π ^ s}) (a * t ^ 2)
  have hr : Set.range (p.comp G.subtype) = Set.range g := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨b, hb, hbx⟩ := x.property
      obtain ⟨t, c, hc, he⟩ := (hdec b).mp hb
      refine ⟨t, ?_⟩
      change g t = p x.val
      rw [← hbx]
      change Ideal.Quotient.mk (Ideal.span {π ^ s}) (a * t ^ 2) =
        Ideal.Quotient.mk (Ideal.span {π ^ s}) b
      rw [he, map_add, hwzero c hc, add_zero]
    · rintro ⟨t, rfl⟩
      refine ⟨⟨Ideal.Quotient.mk (Ideal.span {π ^ N}) (a * t ^ 2), ?_⟩, rfl⟩
      exact ⟨a * t ^ 2, (hdec _).mpr ⟨t, 0, by simp, by simp⟩, rfl⟩
  have hrCard : Nat.card (p.comp G.subtype).range = Nat.card (Set.range g) := by
    change Nat.card (Set.range (p.comp G.subtype)) = _
    rw [hr]
  obtain ⟨j, u, hj⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ha0
    D.uniformizer_irreducible
  have hjv : j = v := ENat.natCast_inj.mp
    ((IsDiscreteValuationRing.addVal_def _ u D.uniformizer_irreducible j hj).symm.trans
      hval)
  subst j
  have hm : s - v ≤ e := by
    omega
  let f := fun t : A => Ideal.Quotient.mk (Ideal.span {π ^ (s - v)}) (t ^ 2)
  have hfib (x y : A) : f x = f y ↔ g x = g y := by
    change _ ↔ Ideal.Quotient.mk (Ideal.span {π ^ s}) (a * x ^ 2) =
      Ideal.Quotient.mk (Ideal.span {π ^ s}) (a * y ^ 2)
    change a = (u : A) * π ^ v at hj
    rw [hj]
    exact (coefficient_fibers D s v u (x ^ 2) (y ^ 2)).symm
  have hgCard : Nat.card (Set.range g) = q ^ ((s - v + 1) / 2) := by
    rw [← Nat.card_congr (rangeEquiv f g hfib)]
    exact card_squares_mod D (s - v) hm
  change Nat.card G = q ^ ((N - w) + ((s - v) + 1) / 2)
  calc
    Nat.card G = Nat.card p.ker * Nat.card (p.comp G.subtype).range :=
      subgroup_card_projection p G hk
    _ = q ^ (N - s) * q ^ ((s - v + 1) / 2) := by
      rw [reducePow_kernel_card D, hrCard, hgCard]
    _ = q ^ ((N - w) + ((s - v) + 1) / 2) := by
      rw [← pow_add]
      congr 1
      dsimp [s]
      omega

theorem normResidue_range_card_explicit (i : ℕ) :
    Nat.card ((L.normResidue D i).range) =
      q ^ (((e + i) - ω i) + ((min (ω i) (e + i) - ν i) + 1) / 2) := by
  rw [L.normResidue_range D i, two_ideal D i]
  exact L.normGroup_quotient_card D _ _ _ _ _
    (L.canonicalNormGenerator_spec π D.uniformizer_irreducible i)
    (L.canonicalNormGenerator_ne_zero π D.uniformizer_irreducible i)
    (L.canonicalNormGenerator_valuation π D.uniformizer_irreducible i)
    (L.canonicalWeightIdeal_eq π D.uniformizer_irreducible i)
    (L.canonicalWeightExponent_bound D i)

theorem canonicalWeight_parity_or_above (i : ℕ) :
    e + i ≤ ω i ∨ (ω i - ν i) % 2 = 1 := by
  by_cases he : L.weightIdeal (L.pairingLattice π i) π =
      Ideal.span {(2 : A)} * L.scaleIdeal (L.pairingLattice π i)
  · left
    apply (DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible (ω i) (e + i)).mp
    rw [← L.canonicalWeightIdeal_eq π D.uniformizer_irreducible i, he]
    calc
      _ ≤ Ideal.span {(2 : A)} * Ideal.span {π ^ i} :=
        Ideal.mul_mono_right (L.pairingLattice_scaleIdeal_le π i)
      _ = Ideal.span {π ^ (e + i)} := by
        rw [Ideal.span_singleton_mul_span_singleton, two_ideal D i]
  · exact Or.inr (L.canonicalWeight_parity_of_ne_two_scale D i he)

theorem normCongruenceIndex_eq_formula (i : ℕ) :
    (L.normCongruenceIndex D i).toNat =
      (((e + i) - ν i) + 1) / 2 + (((e + i) - ω i) + 1) / 2 := by
  have hq : 2 ≤ q := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  apply Nat.pow_right_injective hq
  dsimp only
  rw [← L.normResidue_range_card D i, L.normResidue_range_card_explicit D i]
  congr 1
  have hνω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  have hp := L.canonicalWeight_parity_or_above D i
  by_cases hw : ω i ≤ e + i
  · rw [min_eq_left hw]
    rcases hp with hp | hp <;> omega
  · rw [min_eq_right (by omega : e + i ≤ ω i)]
    omega

theorem normCongruenceIndex_at_scale (i : ℕ) (hω : ω i ≤ e + i) :
    (L.normCongruenceIndex D i).toNat = (e + i) - (ν i + ω i) / 2 := by
  rw [L.normCongruenceIndex_eq_formula D i]
  have hνω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  rcases L.canonicalWeight_parity_or_above D i with hp | hp <;> omega

theorem normCongruenceIndex_of_scaleIdeal_eq (i : ℕ)
    (hs : L.scaleIdeal (L.pairingLattice π i) = Ideal.span {π ^ i}) :
    (L.normCongruenceIndex D i).toNat = (e + i) - (ν i + ω i) / 2 := by
  apply L.normCongruenceIndex_at_scale D i
  apply (DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible (e + i) (ω i)).mp
  rw [← L.canonicalWeightIdeal_eq π D.uniformizer_irreducible i]
  have h := L.two_scaleIdeal_le_weightIdeal (L.pairingLattice π i) π
  rw [hs, Ideal.span_singleton_mul_span_singleton, two_ideal D i] at h
  exact h

/-- The image of an additive subgroup under the quotient by a uniformizer power. -/
def normImageModPow (G : AddSubgroup A) (k : ℕ) : AddSubgroup (A ⧸ Ideal.span {π ^ k}) :=
  G.map (Ideal.Quotient.mk (Ideal.span {π ^ k})).toAddMonoidHom

/-- Reduction by one power has at most q lifts in the image of the same subgroup. -/
theorem normImageModPow_card_succ_le (G : AddSubgroup A) (k : ℕ) :
    Nat.card (normImageModPow D G (k + 1)) ≤ q * Nat.card (normImageModPow D G k) := by
  let p := reducePow D (k + 1) k (Nat.le_succ k)
  let f := p.comp (normImageModPow D G (k + 1)).subtype
  letI := D.quotient_finite (k + 1)
  have hr : f.range = normImageModPow D G k := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨Ideal.Quotient.mk _ x, ⟨x, hx, rfl⟩⟩, rfl⟩
  let toKernel : f.ker → p.ker := fun x => ⟨x.val.val, x.property⟩
  have hker : Nat.card f.ker ≤ Nat.card p.ker := by
    apply Nat.card_le_card_of_injective toKernel
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : p.ker => z.val) h
  have hp : Nat.card p.ker = q := by
    change Nat.card (reducePow D (k + 1) k (Nat.le_succ k)).ker = q
    simpa only [show k + 1 - k = 1 by omega, pow_one] using
      reducePow_kernel_card D (k + 1) k (Nat.le_succ k)
  calc
    Nat.card (normImageModPow D G (k + 1)) = Nat.card f.ker * Nat.card f.range :=
      (AddSubgroup.card_ker_mul_card_range f).symm
    _ ≤ q * Nat.card (normImageModPow D G k) := by
      rw [hr, ← hp]
      exact Nat.mul_le_mul_right _ hker

private def normImageCarrierEquiv {R : Type*} [AddGroup R] (H : AddSubgroup R) :
    (H : Set R) ≃ H :=
  { toFun := fun x => ⟨x.val, x.property⟩
    invFun := fun x => ⟨x.val, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Multiplication by π² on representatives identifies the two images. -/
theorem normImageModPow_mul_pi_sq_card (G : AddSubgroup A) (k : ℕ) :
    Nat.card (normImageModPow D (G.map (AddMonoidHom.mulLeft (π ^ 2))) (k + 2)) =
      Nat.card (normImageModPow D G k) := by
  let f : G → A ⧸ Ideal.span {π ^ k} := fun x => Ideal.Quotient.mk _ x.val
  let g : G → A ⧸ Ideal.span {π ^ (k + 2)} := fun x =>
    Ideal.Quotient.mk _ (π ^ 2 * x.val)
  have hc (x y : G) : g x = g y ↔ f x = f y := by
    change Ideal.Quotient.mk (Ideal.span {π ^ (k + 2)}) (π ^ 2 * x.val) =
      Ideal.Quotient.mk _ (π ^ 2 * y.val) ↔
      Ideal.Quotient.mk (Ideal.span {π ^ k}) x.val = Ideal.Quotient.mk _ y.val
    rw [Ideal.Quotient.eq, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, ← mul_sub, power_cancel D, show k + 2 - 2 = k by omega]
  have hf : Set.range f = (normImageModPow D G k : Set (A ⧸ Ideal.span {π ^ k})) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hg : Set.range g = (normImageModPow D (G.map (AddMonoidHom.mulLeft (π ^ 2)))
      (k + 2) : Set (A ⧸ Ideal.span {π ^ (k + 2)})) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨π ^ 2 * x.val, ⟨x.val, x.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have equiv := rangeEquiv g f hc
  rw [hg, hf] at equiv
  exact Nat.card_congr ((normImageCarrierEquiv _).symm.trans (equiv.trans (normImageCarrierEquiv _)))

/-- At the manuscript depth the norm image has cardinality q to the index. -/
theorem normImageModPow_card_pairingLattice (i : ℕ) :
    Nat.card (normImageModPow D (L.normGroup (L.pairingLattice π i)) (e + i)) =
      q ^ (L.normCongruenceIndex D i).toNat := by
  have h := L.normResidue_range_card D i
  rwa [L.normResidue_range D i, two_ideal D i] at h

end LocalDensityMass.BasedLattice
