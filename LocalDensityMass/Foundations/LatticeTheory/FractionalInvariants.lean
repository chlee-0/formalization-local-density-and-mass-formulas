import LocalDensityMass.Invariants.CanonicalInvariants
import Mathlib.RingTheory.FractionalIdeal.Operations

/-! A-fractional ideals and norm groups inside F for integral sublattices.
The transported core is largest among all fractional ideals contained in the
norm group, not just among transported integral ideals. -/

noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (S : Submodule A (Fin n → A))

/-- The generic Gram form recovers the embedded integral pairing. -/
theorem generic_pairing_algebraMap (x y : Fin n → A) :
    (L.gram.map (algebraMap A F)).toBilin'
      (fun j => algebraMap A F (x j)) (fun j => algebraMap A F (y j)) =
      algebraMap A F (L.h x y) := by
  simp only [h, Matrix.toBilin'_apply, Matrix.map_apply, map_sum, map_mul]

theorem generic_norm_algebraMap (x : Fin n → A) :
    (L.gram.map (algebraMap A F)).toBilin'.toQuadraticMap
      (fun j => algebraMap A F (x j)) = algebraMap A F (L.Q x) :=
  L.generic_pairing_algebraMap x x

def fractionalScale : FractionalIdeal A⁰ F := (L.scaleIdeal S : FractionalIdeal A⁰ F)
def fractionalNorm : FractionalIdeal A⁰ F := (L.normIdeal S : FractionalIdeal A⁰ F)
def fractionalNormGroup : AddSubgroup F :=
  (L.normGroup S).map (algebraMap A F).toAddMonoidHom
def fractionalNormGroupCore : FractionalIdeal A⁰ F :=
  (L.normGroupCore S : FractionalIdeal A⁰ F)
def fractionalWeight (π : A) : FractionalIdeal A⁰ F :=
  (L.weightIdeal S π : FractionalIdeal A⁰ F)

/-- Fractional scale is the A-span of the embedded pairing values. -/
theorem fractionalScale_span :
    (L.fractionalScale S : Submodule A F) =
      Submodule.span A (Set.range (fun p : S × S => algebraMap A F (L.h p.1 p.2))) := by
  rw [fractionalScale, FractionalIdeal.coe_coeIdeal, scaleIdeal,
    IsLocalization.coeSubmodule_span, ← Set.range_comp]
  rfl

theorem fractionalNorm_span :
    (L.fractionalNorm S : Submodule A F) =
      Submodule.span A (Set.range (fun x : S => algebraMap A F (L.Q x))) := by
  rw [fractionalNorm, FractionalIdeal.coe_coeIdeal, normIdeal,
    IsLocalization.coeSubmodule_span, ← Set.range_comp]
  rfl

theorem fractionalScale_span_generic :
    (L.fractionalScale S : Submodule A F) =
      Submodule.span A (Set.range (fun p : S × S =>
        (L.gram.map (algebraMap A F)).toBilin'
          (fun j => algebraMap A F (p.1.val j)) (fun j => algebraMap A F (p.2.val j)))) := by
  simp only [L.generic_pairing_algebraMap]
  exact L.fractionalScale_span S

theorem fractionalNorm_span_generic :
    (L.fractionalNorm S : Submodule A F) =
      Submodule.span A (Set.range (fun x : S =>
        (L.gram.map (algebraMap A F)).toBilin'.toQuadraticMap
          (fun j => algebraMap A F (x.val j)))) := by
  simp only [L.generic_norm_algebraMap]
  exact L.fractionalNorm_span S

theorem mem_fractionalScale_iff (z : F) :
    z ∈ L.fractionalScale S ↔ ∃ a ∈ L.scaleIdeal S, algebraMap A F a = z :=
  FractionalIdeal.mem_coeIdeal A⁰

theorem mem_fractionalNorm_iff (z : F) :
    z ∈ L.fractionalNorm S ↔ ∃ a ∈ L.normIdeal S, algebraMap A F a = z :=
  FractionalIdeal.mem_coeIdeal A⁰

theorem mem_fractionalNormGroup_iff (z : F) :
    z ∈ L.fractionalNormGroup S ↔ ∃ a ∈ L.normGroup S, algebraMap A F a = z :=
  AddSubgroup.mem_map

theorem mem_fractionalNormGroup_algebraMap_iff (a : A) :
    algebraMap A F a ∈ L.fractionalNormGroup S ↔ a ∈ L.normGroup S :=
  AddSubgroup.mem_map_iff_mem (IsFractionRing.injective A F)

/-- Exact source Q(S)+2 scale(S) carrier in the fraction field. -/
theorem mem_fractionalNormGroup_source (z : F) :
    z ∈ L.fractionalNormGroup S ↔ ∃ x : S, ∃ b ∈ L.fractionalScale S,
      z = algebraMap A F (L.Q x) + 2*b := by
  constructor
  · rintro ⟨a, ⟨x,c,hc,rfl⟩, rfl⟩
    refine ⟨x, algebraMap A F c, (L.mem_fractionalScale_iff S _).mpr ⟨c,hc,rfl⟩, ?_⟩
    change algebraMap A F (L.Q x+2*c) = algebraMap A F (L.Q x)+2*algebraMap A F c
    simp only [map_add, map_mul, map_ofNat]
  · rintro ⟨x,b,hb,rfl⟩
    obtain ⟨c,hc,rfl⟩ := (L.mem_fractionalScale_iff S b).mp hb
    refine ⟨L.Q x+2*c, ⟨x,c,hc,rfl⟩, ?_⟩
    change algebraMap A F (L.Q x+2*c) = algebraMap A F (L.Q x)+2*algebraMap A F c
    simp only [map_add, map_mul, map_ofNat]

theorem fractionalNormGroup_square_smul (a : A) {z : F}
    (hz : z ∈ L.fractionalNormGroup S) : (algebraMap A F a)^2*z ∈ L.fractionalNormGroup S := by
  obtain ⟨b,hb,rfl⟩ := (L.mem_fractionalNormGroup_iff S z).mp hz
  refine ⟨a^2*b, L.normGroup_square_smul S a hb, ?_⟩
  simp

theorem fractionalNorm_le_scale : L.fractionalNorm S ≤ L.fractionalScale S :=
  (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr (L.normIdeal_le_scaleIdeal S)

theorem fractionalNormGroup_le_norm :
    ∀ z ∈ L.fractionalNormGroup S, z ∈ L.fractionalNorm S := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (L.mem_fractionalNormGroup_iff S z).mp hz
  exact (L.mem_fractionalNorm_iff S _).mpr ⟨a,L.normGroup_le_normIdeal S ha,rfl⟩

theorem fractionalNormGroupCore_le_normGroup :
    ∀ z ∈ L.fractionalNormGroupCore S, z ∈ L.fractionalNormGroup S := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal A⁰).mp hz
  exact (L.mem_fractionalNormGroup_algebraMap_iff S a).mpr
    (L.normGroupCore_le_normGroup S ha)

/-- The core's universal property ranges over every fractional ideal. -/
theorem fractionalIdeal_le_normGroupCore_iff (J : FractionalIdeal A⁰ F) :
    J ≤ L.fractionalNormGroupCore S ↔ ∀ z ∈ J, z ∈ L.fractionalNormGroup S := by
  constructor
  · intro h z hz
    exact L.fractionalNormGroupCore_le_normGroup S z (h hz)
  · intro h
    have hJ : J ≤ 1 := by
      intro z hz
      obtain ⟨a,ha,heq⟩ := (L.mem_fractionalNormGroup_iff S z).mp (h z hz)
      exact (FractionalIdeal.mem_one_iff A⁰).mpr ⟨a,heq⟩
    obtain ⟨I,hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ
    rw [← hI]
    apply (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr
    apply (L.ideal_le_normGroupCore_iff S I).mpr
    intro a ha
    apply (L.mem_fractionalNormGroup_algebraMap_iff S a).mp
    exact h _ (hI ▸ FractionalIdeal.mem_coeIdeal_of_mem A⁰ ha)

/-- The integral weight transports to the source fractional-ideal definition. -/
theorem fractionalWeight_source (π : A) :
    L.fractionalWeight S π =
      FractionalIdeal.spanSingleton A⁰ (2 : F) * L.fractionalScale S +
      FractionalIdeal.spanSingleton A⁰ (algebraMap A F π) * L.fractionalNormGroupCore S := by
  simp only [fractionalWeight, weightIdeal, FractionalIdeal.coeIdeal_sup,
    FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton, map_ofNat,
    fractionalScale, fractionalNormGroupCore]

theorem fractionalWeight_le_norm (π : A) : L.fractionalWeight S π ≤ L.fractionalNorm S :=
  (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr (L.weightIdeal_le_normIdeal S π)

theorem two_fractionalScale_le_weight (π : A) :
    FractionalIdeal.spanSingleton A⁰ (2 : F) * L.fractionalScale S ≤ L.fractionalWeight S π := by
  rw [L.fractionalWeight_source S π]
  exact le_sup_left

def IsFractionalNormGenerator (z : F) : Prop :=
  z ∈ L.fractionalNormGroup S ∧ FractionalIdeal.spanSingleton A⁰ z = L.fractionalNorm S

/-- Generators in the embedded integral carrier have exactly the old semantics. -/
theorem isFractionalNormGenerator_algebraMap_iff (a : A) :
    L.IsFractionalNormGenerator S (algebraMap A F a) ↔ L.IsNormGenerator S a := by
  unfold IsFractionalNormGenerator IsNormGenerator
  rw [L.mem_fractionalNormGroup_algebraMap_iff S a,
    ← FractionalIdeal.coeIdeal_span_singleton]
  exact and_congr_right (fun _ => FractionalIdeal.coeIdeal_inj)

theorem IsFractionalNormGenerator.exists_integral {z : F}
    (hz : L.IsFractionalNormGenerator S z) :
    ∃ a : A, algebraMap A F a = z ∧ L.IsNormGenerator S a := by
  obtain ⟨a,ha,heq⟩ := (L.mem_fractionalNormGroup_iff S z).mp hz.1
  exact ⟨a, heq, (L.isFractionalNormGenerator_algebraMap_iff S a).mp (heq ▸ hz)⟩

@[simp] theorem fractionalScale_bot : L.fractionalScale ⊥ = 0 := by
  simp [fractionalScale]

@[simp] theorem fractionalNorm_bot : L.fractionalNorm ⊥ = 0 := by
  simp [fractionalNorm]

@[simp] theorem fractionalWeight_bot (π : A) : L.fractionalWeight ⊥ π = 0 := by
  simp [fractionalWeight]

@[simp] theorem fractionalNormGroup_bot : L.fractionalNormGroup ⊥ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro z hz
  have h := L.fractionalNormGroup_le_norm ⊥ z hz
  simpa using h

@[simp] theorem fractionalNormGroupCore_bot : L.fractionalNormGroupCore ⊥ = 0 := by
  ext z
  constructor
  · intro hz
    have h := L.fractionalNormGroup_le_norm ⊥ z
      (L.fractionalNormGroupCore_le_normGroup ⊥ z hz)
    simpa using h
  · intro hz
    have hz0 : z = 0 := (FractionalIdeal.mem_zero_iff A⁰).mp hz
    rw [hz0]
    exact (L.fractionalNormGroupCore ⊥).zero_mem

variable [CharZero A] [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)

theorem canonicalFractionalNorm_eq (i : ℕ) :
    L.fractionalNorm (L.pairingLattice π i) =
      FractionalIdeal.spanSingleton A⁰ ((algebraMap A F π)^(L.canonicalNormExponent π hπ i)) := by
  rw [fractionalNorm, L.canonicalNormIdeal_eq π hπ i, FractionalIdeal.coeIdeal_span_singleton, map_pow]

theorem canonicalFractionalWeight_eq (i : ℕ) :
    L.fractionalWeight (L.pairingLattice π i) π =
      FractionalIdeal.spanSingleton A⁰ ((algebraMap A F π)^(L.canonicalWeightExponent π hπ i)) := by
  rw [fractionalWeight, L.canonicalWeightIdeal_eq π hπ i, FractionalIdeal.coeIdeal_span_singleton, map_pow]

theorem canonicalFractionalNormGenerator_spec (i : ℕ) :
    L.IsFractionalNormGenerator (L.pairingLattice π i)
      (algebraMap A F (L.canonicalNormGenerator π hπ i)) :=
  (L.isFractionalNormGenerator_algebraMap_iff _ _).mpr (L.canonicalNormGenerator_spec π hπ i)

theorem canonicalFractionalNormGenerator_ne_zero (i : ℕ) :
    algebraMap A F (L.canonicalNormGenerator π hπ i) ≠ 0 := by
  intro hz
  apply L.canonicalNormGenerator_ne_zero π hπ i
  apply IsFractionRing.injective A F
  simpa only [map_zero] using hz

end LocalDensityMass.BasedLattice
