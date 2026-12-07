import LocalDensityMass.Geometry.Smoothening.SmoothReducedFibreNormRange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Nilpotent.Basic

/-! The norm range of `lem:norm-linearization` for an essentially smooth
A-algebra R. Here R is the localization of a smooth A-algebra B at any
submonoid, with scalar tower A → B → R. Flatness over A follows by
transitivity, and clearing denominators transfers reducedness of the special
fibre from B to R. The argument applies to zero special fibres and to
subsingleton R, without a domain or fraction-field hypothesis. -/
noncomputable section
universe u
namespace LocalDensityMass.BasedLattice

section Localized
variable {A κ B : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  [CommRing B] [Algebra A B] {R : Type*} [CommRing R] [Algebra A R] [Algebra B R]
  [IsScalarTower A B R]

/-- If π-square divisibility reflects to π-divisibility in B, the same holds in
every localization of B, by clearing denominators. -/
theorem localization_pi_dvd_sq (S : Submonoid B) [IsLocalization S R]
    (hB : ∀ y : B, algebraMap A B D.uniformizer ∣ y ^ 2 → algebraMap A B D.uniformizer ∣ y)
    (x : R) (hx : algebraMap A R D.uniformizer ∣ x ^ 2) :
    algebraMap A R D.uniformizer ∣ x := by
  have hpR : algebraMap A R D.uniformizer =
      algebraMap B R (algebraMap A B D.uniformizer) :=
    IsScalarTower.algebraMap_apply A B R _
  rw [hpR] at hx ⊢
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (M := S) x
  obtain ⟨r, hr⟩ := hx
  obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj (M := S) r
  change x * algebraMap B R (s : B) = algebraMap B R b at hbs
  change r * algebraMap B R (t : B) = algebraMap B R c at hct
  have heq : algebraMap B R (b ^ 2 * t) =
      algebraMap B R (algebraMap A B D.uniformizer * c * (s : B) ^ 2) := by
    simp only [map_mul, map_pow]
    rw [← hbs, ← hct]
    linear_combination (algebraMap B R (s : B) ^ 2 * algebraMap B R (t : B)) * hr
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists (M := S) (S := R)).mp heq
  have hsq : algebraMap A B D.uniformizer ∣ ((w : B) * t * b) ^ 2 :=
    ⟨(w : B) ^ 2 * t * c * (s : B) ^ 2, by linear_combination ((w : B) * t) * hw⟩
  obtain ⟨d, hd⟩ := hB _ hsq
  have hmem : (w : B) * t * s ∈ S := S.mul_mem (S.mul_mem w.2 t.2) s.2
  have hunit : IsUnit (algebraMap B R ((w : B) * t * s)) :=
    IsLocalization.map_units R (⟨_, hmem⟩ : S)
  refine (hunit.dvd_mul_right).mp ⟨algebraMap B R d, ?_⟩
  calc x * algebraMap B R ((w : B) * t * s)
      = algebraMap B R ((w : B) * t) * (x * algebraMap B R (s : B)) := by
        rw [map_mul]; ring
    _ = algebraMap B R ((w : B) * t * b) := by rw [hbs, ← map_mul]
    _ = algebraMap B R (algebraMap A B D.uniformizer) * algebraMap B R d := by
        rw [hd, map_mul]

/-- A reduced special fibre of B gives a reduced special fibre of every localization. -/
theorem localization_reducedFibre (S : Submonoid B) [IsLocalization S R]
    (hB : IsReduced (B ⧸ Ideal.span ({algebraMap A B D.uniformizer} : Set B))) :
    IsReduced (R ⧸ Ideal.span ({algebraMap A R D.uniformizer} : Set R)) := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro z hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : algebraMap A R D.uniformizer ∣ x ^ 2 := by
    rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact localization_pi_dvd_sq D S
    (fun y hy => (reducedFibre_pi_dvd_sq_iff D hB y).mp hy) x hx

/-- Flatness of a localization of a smooth A-algebra, by transitivity through B. -/
theorem localizedSmooth_flat [Algebra.Smooth A B] (S : Submonoid B) [IsLocalization S R] :
    Module.Flat A R := by
  haveI : Module.Flat B R := IsLocalization.flat R S
  exact Module.Flat.trans A B R

/-- The special fibre of a localization of a smooth A-algebra is reduced. -/
theorem localizedSmooth_reducedFibre [Algebra.Smooth A B] (S : Submonoid B)
    [IsLocalization S R] :
    IsReduced (R ⧸ Ideal.span ({algebraMap A R D.uniformizer} : Set R)) :=
  localization_reducedFibre D S (smooth_reducedFibre (R := B) D)
end Localized

section LocalizedRange
variable {A F κ B : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing B] [Algebra A B] {R : Type*} [CommRing R] [Algebra A R] [Algebra B R]
  [IsScalarTower A B R]

/-- Pairing range for every localization of a smooth A-algebra. -/
theorem localizedSmooth_pairingRange_iff [Algebra.Smooth A B] (S : Submonoid B)
    [IsLocalization S R] (i : ℕ) (x : Fin n → R) :
    x ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) (L.pairingLattice D.uniformizer i)) ↔
      ∀ y, algebraMap A R D.uniformizer ^ i ∣ L.scalarGram R x y := by
  haveI := localizedSmooth_flat (A := A) (B := B) (R := R) S
  exact L.scalarGram_pairing_range_of_flat D.uniformizer i x

/-- Domain-free norm range for every essentially smooth A-algebra, presented as a
localization of a smooth A-algebra at an arbitrary submonoid. -/
theorem localizedSmooth_normRange_iff [Algebra.Smooth A B] (S : Submonoid B)
    [IsLocalization S R] (i : ℕ) (x : Fin n → R) :
    x ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) (L.normLattice D.uniformizer i)) ↔
      (∀ y, algebraMap A R D.uniformizer ^ i ∣ L.scalarGram R x y) ∧
        2 * algebraMap A R D.uniformizer ^ i ∣ L.scalarGram R x x := by
  haveI := localizedSmooth_flat (A := A) (B := B) (R := R) S
  exact L.reducedFibre_normRange_iff D (localizedSmooth_reducedFibre D S) i x
end LocalizedRange
end LocalDensityMass.BasedLattice
