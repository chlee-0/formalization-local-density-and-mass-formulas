module

public import LocalDensityMass.Lattice.LocalLattice
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! Scale and norm ideals, additive norm group and weight ideal for
integral sublattices. Fractional-ideal transport and their Jordan/valuation
formulas are separate bridges. Zero submodules are allowed. -/

noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (S : Submodule A (Fin n → A))

def scaleIdeal : Ideal A := Ideal.span (Set.range (fun p : S × S => L.h p.1 p.2))
def normIdeal : Ideal A := Ideal.span (Set.range (fun x : S => L.Q x))

theorem pairing_mem_scaleIdeal (x y : S) : L.h x y ∈ L.scaleIdeal S :=
  Ideal.subset_span ⟨(x,y), rfl⟩

theorem norm_mem_normIdeal (x : S) : L.Q x ∈ L.normIdeal S :=
  Ideal.subset_span ⟨x, rfl⟩

theorem normIdeal_le_scaleIdeal : L.normIdeal S ≤ L.scaleIdeal S := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact L.pairing_mem_scaleIdeal S x x

theorem two_pairing_mem_normIdeal (x y : S) : 2 * L.h x y ∈ L.normIdeal S := by
  have hp := L.Q_polar x y
  dsimp [QuadraticMap.polar] at hp
  rw [← hp]
  exact (L.normIdeal S).sub_mem
    ((L.normIdeal S).sub_mem (L.norm_mem_normIdeal S (x+y)) (L.norm_mem_normIdeal S x))
    (L.norm_mem_normIdeal S y)

theorem two_mul_mem_normIdeal {a : A} (ha : a ∈ L.scaleIdeal S) :
    2 * a ∈ L.normIdeal S := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨⟨x,y⟩, rfl⟩ := ha
      exact L.two_pairing_mem_normIdeal S x y
  | zero => simp
  | add a b ha hb ia ib => simpa [mul_add] using (L.normIdeal S).add_mem ia ib
  | smul r a ha ia =>
      simpa [smul_eq_mul, mul_left_comm] using (L.normIdeal S).mul_mem_left r ia

/-- Norm group h(S)+2 scale(S), with additive closure proved. -/
def normGroup : AddSubgroup A where
  carrier := {a | ∃ x : S, ∃ b ∈ L.scaleIdeal S, a = L.Q x + 2 * b}
  zero_mem' := ⟨0, 0, by simp, by simp [Q, h]⟩
  add_mem' := by
    rintro a b ⟨x,c,hc,rfl⟩ ⟨y,d,hd,rfl⟩
    refine ⟨x+y, c+d-L.h x y,
      (L.scaleIdeal S).sub_mem ((L.scaleIdeal S).add_mem hc hd)
        (L.pairing_mem_scaleIdeal S x y), ?_⟩
    have hp := L.Q_polar x y
    dsimp [QuadraticMap.polar] at hp
    change L.Q x + 2*c + (L.Q y + 2*d) =
      L.Q ((x : Fin n → A)+y) + 2*(c+d-L.h x y)
    linear_combination -hp
  neg_mem' := by
    rintro a ⟨x,b,hb,rfl⟩
    refine ⟨x, -L.Q x-b, (L.scaleIdeal S).sub_mem
      ((L.scaleIdeal S).neg_mem (L.normIdeal_le_scaleIdeal S (L.norm_mem_normIdeal S x))) hb, ?_⟩
    ring

theorem mem_normGroup_iff (a : A) :
    a ∈ L.normGroup S ↔ ∃ x : S, ∃ b ∈ L.scaleIdeal S, a = L.Q x + 2*b := Iff.rfl

theorem normGroup_le_normIdeal : L.normGroup S ≤ (L.normIdeal S).toAddSubgroup := by
  rintro a ⟨x,b,hb,rfl⟩
  exact (L.normIdeal S).add_mem (L.norm_mem_normIdeal S x) (L.two_mul_mem_normIdeal S hb)

/-- Largest ideal contained in the additive norm group. -/
def normGroupCore : Ideal A where
  carrier := {a | ∀ r : A, r*a ∈ L.normGroup S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb r
    simpa [mul_add] using (L.normGroup S).add_mem (ha r) (hb r)
  smul_mem' := by
    intro r a ha t
    simpa [smul_eq_mul, mul_assoc] using ha (t*r)

theorem normGroupCore_le_normGroup :
    (L.normGroupCore S).toAddSubgroup ≤ L.normGroup S := by
  intro a ha
  simpa using ha 1

theorem ideal_le_normGroupCore_iff (I : Ideal A) :
    I ≤ L.normGroupCore S ↔ I.toAddSubgroup ≤ L.normGroup S := by
  constructor
  · intro h
    exact le_trans h (L.normGroupCore_le_normGroup S)
  · intro h a ha r
    exact h (I.mul_mem_left r ha)

def weightIdeal (π : A) : Ideal A :=
  Ideal.span {(2 : A)} * L.scaleIdeal S ⊔ Ideal.span {π} * L.normGroupCore S

theorem two_scaleIdeal_le_normIdeal :
    Ideal.span {(2 : A)} * L.scaleIdeal S ≤ L.normIdeal S := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
  simpa [mul_assoc, mul_left_comm] using
    (L.normIdeal S).mul_mem_left r (L.two_mul_mem_normIdeal S hb)

theorem two_scaleIdeal_le_weightIdeal (π : A) :
    Ideal.span {(2 : A)} * L.scaleIdeal S ≤ L.weightIdeal S π := le_sup_left

theorem weightIdeal_le_normIdeal (π : A) : L.weightIdeal S π ≤ L.normIdeal S := by
  apply sup_le (L.two_scaleIdeal_le_normIdeal S)
  apply Ideal.mul_le.mpr
  intro a _ b hb
  exact (L.normIdeal S).mul_mem_left a
    (L.normGroup_le_normIdeal S (L.normGroupCore_le_normGroup S hb))

theorem normGroup_square_smul (a : A) {b : A} (hb : b ∈ L.normGroup S) :
    a^2*b ∈ L.normGroup S := by
  obtain ⟨x,c,hc,rfl⟩ := hb
  refine ⟨a • x, a^2*c, (L.scaleIdeal S).mul_mem_left _ hc, ?_⟩
  simp only [Submodule.coe_smul_of_tower, QuadraticMap.map_smul, smul_eq_mul]
  ring

theorem normGroupCore_contains_two_scale :
    Ideal.span {(2 : A)} * L.scaleIdeal S ≤ L.normGroupCore S := by
  apply Ideal.mul_le.mpr
  intro a ha b hb t
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨0, t*r*b, ?_, ?_⟩
  · simpa only [mul_assoc] using (L.scaleIdeal S).mul_mem_left t
      ((L.scaleIdeal S).mul_mem_left r hb)
  · simp only [Submodule.coe_zero, QuadraticMap.map_zero, zero_add]
    ring

theorem scaleIdeal_mono {S T : Submodule A (Fin n → A)} (hST : S ≤ T) :
    L.scaleIdeal S ≤ L.scaleIdeal T := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨x,y⟩, rfl⟩
  exact L.pairing_mem_scaleIdeal T ⟨x, hST x.property⟩ ⟨y, hST y.property⟩

theorem normIdeal_mono {S T : Submodule A (Fin n → A)} (hST : S ≤ T) :
    L.normIdeal S ≤ L.normIdeal T := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact L.norm_mem_normIdeal T ⟨x, hST x.property⟩

theorem normGroup_mono {S T : Submodule A (Fin n → A)} (hST : S ≤ T) :
    L.normGroup S ≤ L.normGroup T := by
  rintro _ ⟨x,b,hb,ha⟩
  exact ⟨⟨x, hST x.property⟩, b, L.scaleIdeal_mono hST hb, ha⟩

@[simp] theorem scaleIdeal_bot : L.scaleIdeal ⊥ = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨x,y⟩, rfl⟩
  have hx : (x : Fin n → A) = 0 := x.property
  simp [hx]

@[simp] theorem normIdeal_bot : L.normIdeal ⊥ = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  have hx : (x : Fin n → A) = 0 := x.property
  simp [hx]

@[simp] theorem weightIdeal_bot (π : A) : L.weightIdeal ⊥ π = ⊥ := by
  apply le_antisymm ?_ bot_le
  simpa using L.weightIdeal_le_normIdeal ⊥ π

/-- Canonical A_i scale containment; equality at an occurring Jordan scale
requires the still-open modular splitting comparison. -/
theorem pairingLattice_scaleIdeal_le (π : A) (i : ℕ) :
    L.scaleIdeal (L.pairingLattice π i) ≤ Ideal.span {π^i} := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨x,y⟩, rfl⟩
  exact Ideal.mem_span_singleton.mpr (x.property y)

/-- The B_i norm ideal satisfies its normalization condition. -/
theorem normLattice_normIdeal_le (π : A) (i : ℕ) :
    L.normIdeal (L.normLattice π i) ≤ Ideal.span {2*π^i} := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact Ideal.mem_span_singleton.mpr x.property.2

end LocalDensityMass.BasedLattice
