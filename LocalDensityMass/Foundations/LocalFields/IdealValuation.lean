import LocalDensityMass.Lattice.LatticeIdeals

/-! Normalized DVR exponents of integral ideals. The zero ideal has
exponent ∞. Norm generators below belong to the norm group; neither
fractional transport nor the norm-group decomposition is assumed. -/

noncomputable section
namespace LocalDensityMass
namespace DVR

variable {A : Type*} [CommRing A] [IsDomain A]
variable (π : A) (hπ : Irreducible π)

include hπ in
/-- Ideal containment reverses the order of uniformizer powers. -/
theorem span_pow_le_span_pow_iff (m n : ℕ) :
    Ideal.span {π^m} ≤ Ideal.span {π^n} ↔ n ≤ m := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change π^m ∈ Ideal.span {π^n} ↔ n ≤ m
  rw [Ideal.mem_span_singleton]
  exact pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit

include hπ in
theorem span_pow_ne_bot (m : ℕ) : Ideal.span {π^m} ≠ ⊥ := by
  intro h
  have hm : π^m ∈ (⊥ : Ideal A) := h ▸ Ideal.mem_span_singleton_self _
  exact pow_ne_zero m hπ.ne_zero (show π^m = 0 from hm)

variable [IsDiscreteValuationRing A]

/-- Exponent of an integral ideal, including ∞ at zero. -/
def idealExponent (I : Ideal A) : ℕ∞ := by
  classical
  exact if h : I = ⊥ then ⊤ else
    ((Classical.choose (IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h hπ) : ℕ) : ℕ∞)

@[simp] theorem idealExponent_bot : idealExponent π hπ ⊥ = ⊤ := by
  simp [idealExponent]

theorem idealExponent_spec {I : Ideal A} (hI : I ≠ ⊥) :
    ∃ k : ℕ, idealExponent π hπ I = k ∧ I = Ideal.span {π^k} := by
  refine ⟨_, ?_, Classical.choose_spec
    (IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hπ)⟩
  simp [idealExponent, hI]

@[simp] theorem idealExponent_span_pow (m : ℕ) :
    idealExponent π hπ (Ideal.span {π^m}) = m := by
  obtain ⟨k, hk, hI⟩ := idealExponent_spec π hπ (span_pow_ne_bot π hπ m)
  have hkm : k = m := Nat.le_antisymm
    ((span_pow_le_span_pow_iff π hπ m k).mp hI.le)
    ((span_pow_le_span_pow_iff π hπ k m).mp hI.ge)
  simpa [hkm] using hk

@[simp] theorem idealExponent_eq_top_iff (I : Ideal A) :
    idealExponent π hπ I = ⊤ ↔ I = ⊥ := by
  by_cases hI : I = ⊥
  · simp [hI]
  · obtain ⟨k, hk, _⟩ := idealExponent_spec π hπ hI
    simp [hk, hI]

theorem idealExponent_le_iff (I J : Ideal A) :
    idealExponent π hπ I ≤ idealExponent π hπ J ↔ J ≤ I := by
  by_cases hI : I = ⊥
  · simp [hI, idealExponent_eq_top_iff]
  by_cases hJ : J = ⊥
  · simp [hJ]
  obtain ⟨m, hm, hIm⟩ := idealExponent_spec π hπ hI
  obtain ⟨n, hn, hJn⟩ := idealExponent_spec π hπ hJ
  rw [hm, hn, hIm, hJn, span_pow_le_span_pow_iff π hπ]
  simp

theorem idealExponent_antitone : Antitone (idealExponent π hπ) := by
  intro I J hIJ
  exact (idealExponent_le_iff π hπ J I).mpr hIJ

theorem idealExponent_eq_iff (I J : Ideal A) :
    idealExponent π hπ I = idealExponent π hπ J ↔ I = J := by
  constructor
  · intro h
    exact le_antisymm ((idealExponent_le_iff π hπ J I).mp h.ge)
      ((idealExponent_le_iff π hπ I J).mp h.le)
  · rintro rfl
    rfl

include π hπ in
/-- A nonzero generated ideal has a generator among its generating set.
This is a DVR fact, not an assumption of norm-generator existence. -/
theorem exists_span_generator {T : Set A} (hT : Ideal.span T ≠ ⊥) :
    ∃ a ∈ T, Ideal.span {a} = Ideal.span T := by
  obtain ⟨k, _, hk⟩ := idealExponent_spec π hπ hT
  have hnot : ¬ Ideal.span T ≤ Ideal.span {π^(k+1)} := by
    rw [hk, span_pow_le_span_pow_iff π hπ]
    omega
  have hex : ∃ a ∈ T, a ∉ Ideal.span {π^(k+1)} := by
    by_contra h
    push_neg at h
    exact hnot (Ideal.span_le.mpr h)
  obtain ⟨a, ha, hna⟩ := hex
  have hspan : Ideal.span {a} ≤ Ideal.span T :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ha))
  have hnonzero : Ideal.span {a} ≠ ⊥ := by
    intro hz
    have haz : a ∈ (⊥ : Ideal A) := hz ▸ Ideal.mem_span_singleton_self a
    change a = 0 at haz
    exact hna (haz ▸ (Ideal.span {π^(k+1)}).zero_mem)
  obtain ⟨m, _, hm⟩ := idealExponent_spec π hπ hnonzero
  have hkm : k ≤ m := (span_pow_le_span_pow_iff π hπ m k).mp (by simpa [hk, hm] using hspan)
  have hmk : m < k+1 := by
    by_contra h
    have hle := (span_pow_le_span_pow_iff π hπ m (k+1)).mpr (by omega)
    exact hna (hle (hm ▸ Ideal.mem_span_singleton_self a))
  have hmk' : m = k := by omega
  exact ⟨a, ha, by rw [hm, hk, hmk']⟩

theorem idealExponent_mul (I J : Ideal A) :
    idealExponent π hπ (I*J) = idealExponent π hπ I + idealExponent π hπ J := by
  by_cases hI : I = ⊥
  · simp [hI]
  by_cases hJ : J = ⊥
  · simp [hJ]
  obtain ⟨m, hm, hIm⟩ := idealExponent_spec π hπ hI
  obtain ⟨n, hn, hJn⟩ := idealExponent_spec π hπ hJ
  rw [hm, hn, hIm, hJn, Ideal.span_singleton_mul_span_singleton, ← pow_add,
    idealExponent_span_pow]
  simp

@[simp] theorem idealExponent_top : idealExponent π hπ ⊤ = 0 := by
  simpa using idealExponent_span_pow π hπ 0

/-- The principal-ideal exponent agrees with Mathlib's normalized valuation. -/
theorem idealExponent_span_eq_addVal (a : A) :
    idealExponent π hπ (Ideal.span {a}) = IsDiscreteValuationRing.addVal A a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [IsDiscreteValuationRing.addVal_def a u hπ k hu, hu,
    Ideal.span_singleton_mul_left_unit u.isUnit, idealExponent_span_pow]

/-- The normalized ideal exponent is independent of the chosen uniformizer. -/
theorem idealExponent_uniformizer_independent (ϖ : A) (hϖ : Irreducible ϖ) (I : Ideal A) :
    idealExponent π hπ I = idealExponent ϖ hϖ I := by
  by_cases hI : I = ⊥
  · simp [hI]
  obtain ⟨k, _, hk⟩ := idealExponent_spec π hπ hI
  rw [hk, idealExponent_span_eq_addVal, idealExponent_span_eq_addVal]

end DVR

namespace BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (S : Submodule A (Fin n → A))
    (π : A) (hπ : Irreducible π)

def scaleExponent : ℕ∞ := DVR.idealExponent π hπ (L.scaleIdeal S)
def normExponent : ℕ∞ := DVR.idealExponent π hπ (L.normIdeal S)
def weightExponent : ℕ∞ := DVR.idealExponent π hπ (L.weightIdeal S π)

/-- Norm-generator definition, with group membership. -/
def IsNormGenerator (a : A) : Prop :=
  a ∈ L.normGroup S ∧ Ideal.span {a} = L.normIdeal S

include π hπ in
/-- A nonzero norm ideal admits a represented norm generator. -/
theorem exists_represented_normGenerator (hS : L.normIdeal S ≠ ⊥) :
    ∃ x : S, L.IsNormGenerator S (L.Q x) := by
  obtain ⟨a, ⟨x, rfl⟩, ha⟩ := DVR.exists_span_generator π hπ hS
  exact ⟨x, ⟨⟨x, 0, by simp, by simp⟩, ha⟩⟩

omit [IsDiscreteValuationRing A] in
theorem IsNormGenerator.ne_zero {a : A} (ha : L.IsNormGenerator S a)
    (hS : L.normIdeal S ≠ ⊥) : a ≠ 0 := by
  intro hz
  apply hS
  rw [← ha.2, hz]
  simp

theorem IsNormGenerator.exponent {a : A} (ha : L.IsNormGenerator S a) :
    DVR.idealExponent π hπ (Ideal.span {a}) = L.normExponent S π hπ := by
  rw [ha.2]
  rfl

theorem IsNormGenerator.valuation {a : A} (ha : L.IsNormGenerator S a) :
    IsDiscreteValuationRing.addVal A a = L.normExponent S π hπ := by
  rw [← DVR.idealExponent_span_eq_addVal π hπ a]
  exact ha.exponent L S π hπ

theorem scaleExponent_le_normExponent :
    L.scaleExponent S π hπ ≤ L.normExponent S π hπ :=
  DVR.idealExponent_antitone π hπ (L.normIdeal_le_scaleIdeal S)

theorem normExponent_le_weightExponent :
    L.normExponent S π hπ ≤ L.weightExponent S π hπ :=
  DVR.idealExponent_antitone π hπ (L.weightIdeal_le_normIdeal S π)

theorem weightExponent_le_two_scaleExponent :
    L.weightExponent S π hπ ≤
      DVR.idealExponent π hπ (Ideal.span {(2 : A)}) + L.scaleExponent S π hπ := by
  simpa [weightExponent, scaleExponent, DVR.idealExponent_mul] using
    DVR.idealExponent_antitone π hπ (L.two_scaleIdeal_le_weightIdeal S π)

@[simp] theorem scaleExponent_bot : L.scaleExponent ⊥ π hπ = ⊤ := by
  simp [scaleExponent]

@[simp] theorem normExponent_bot : L.normExponent ⊥ π hπ = ⊤ := by
  simp [normExponent]

@[simp] theorem weightExponent_bot : L.weightExponent ⊥ π hπ = ⊤ := by
  simp [weightExponent]

theorem pairingLattice_scaleExponent_bound (i : ℕ) :
    (i : ℕ∞) ≤ L.scaleExponent (L.pairingLattice π i) π hπ := by
  simpa [scaleExponent] using
    DVR.idealExponent_antitone π hπ (L.pairingLattice_scaleIdeal_le π i)

theorem normExponent_finite_iff : L.normExponent S π hπ ≠ ⊤ ↔ L.normIdeal S ≠ ⊥ := by
  exact not_congr (DVR.idealExponent_eq_top_iff π hπ (L.normIdeal S))

variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2] [CharZero A]
variable (D : DyadicBase A κ)

include D in
theorem twoIdeal_exponent :
    DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span {(2 : A)}) =
      D.ramificationIndex := by
  rw [D.two_eq, Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]
  exact DVR.idealExponent_span_pow _ _ _

theorem weightExponent_bound :
    L.weightExponent S D.uniformizer D.uniformizer_irreducible ≤
      (D.ramificationIndex : ℕ∞) + L.scaleExponent S D.uniformizer D.uniformizer_irreducible := by
  simpa [twoIdeal_exponent D] using
    L.weightExponent_le_two_scaleExponent S D.uniformizer D.uniformizer_irreducible

/-- Conditional bound at a scale whose ideal is known.
The Jordan identification supplying this equality is a separate obligation. -/
theorem canonical_weightExponent_bound (i : ℕ)
    (hscale : L.scaleIdeal (L.pairingLattice D.uniformizer i) =
      Ideal.span {D.uniformizer^i}) :
    L.weightExponent (L.pairingLattice D.uniformizer i)
      D.uniformizer D.uniformizer_irreducible ≤ (D.ramificationIndex+i : ℕ) := by
  simpa [scaleExponent, hscale] using
    L.weightExponent_bound (L.pairingLattice D.uniformizer i) D

theorem normLattice_normExponent_bound (i : ℕ) :
    (D.ramificationIndex+i : ℕ) ≤ L.normExponent (L.normLattice D.uniformizer i)
      D.uniformizer D.uniformizer_irreducible := by
  have h := DVR.idealExponent_antitone D.uniformizer D.uniformizer_irreducible
    (L.normLattice_normIdeal_le D.uniformizer i)
  rw [← Ideal.span_singleton_mul_span_singleton, DVR.idealExponent_mul,
    twoIdeal_exponent D, DVR.idealExponent_span_pow] at h
  simpa [normExponent] using h

end BasedLattice
end LocalDensityMass
