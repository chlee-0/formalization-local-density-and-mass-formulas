import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Etale.Field

/-! Literal power images over a perfect coefficient field. Only the coefficient
field has CharP2;the receiving algebra may be zero and nonreduced. -/
noncomputable section
namespace LocalDensityMass.PerfectPowerImageReduced
universe u
variable (k B : Type u) [Field k] [CharP k 2] [CommRing B] [Algebra k B]

/-- Squaring is a ring map even for the zero receiving algebra. -/
def square : B →+* B where
  toFun x := x ^ 2
  map_zero' := zero_pow (by decide)
  map_one' := one_pow _
  map_add' x y := by
    simp only [add_sq, PrimitiveFrobeniusCoordinates.two_eq_zero k B, zero_mul, add_zero]
  map_mul' x y := mul_pow x y 2

/-- Whole iterated power map,without a receiving CharP or reducedness instance. -/
def powerHom : ℕ → B →+* B
  | 0 => RingHom.id B
  | n + 1 => (square k B).comp (powerHom n)

theorem powerHom_apply (n : ℕ) (b : B) : powerHom k B n b = b ^ (2 ^ n) := by
  induction n with
  | zero => simp [powerHom]
  | succ n ih =>
    change (powerHom k B n b) ^ 2 = _
    rw [ih, ← pow_mul, pow_succ]

variable [PerfectRing k 2]

/-- Perfect scalar roots make the entire power range a k-subalgebra. -/
def powerRange (n : ℕ) : Subalgebra k B where
  carrier := Set.range (powerHom k B n)
  zero_mem' := ⟨0, map_zero _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ _ _⟩
  algebraMap_mem' c := by
    let d := (iterateFrobeniusEquiv k 2 n).symm c
    have hd : d ^ (2 ^ n) = c := (iterateFrobeniusEquiv k 2 n).apply_symm_apply c
    refine ⟨algebraMap k B d, ?_⟩
    rw [powerHom_apply, ← map_pow, hd]

/-- Every element of the single-coordinate image has a power preimage. -/
theorem adjoin_le_powerRange (r : B) (n : ℕ) :
    Algebra.adjoin k ({r ^ (2 ^ n)} : Set B) ≤ powerRange k B n := by
  apply Algebra.adjoin_le
  intro x hx
  have hx' : x = r ^ (2 ^ n) := Set.mem_singleton_iff.mp hx
  subst x
  exact ⟨r, powerHom_apply k B n r⟩

/-- Literal preimage of a k-subalgebra under the whole semilinear power map. -/
def powerPreimage (n : ℕ) (S : Subalgebra k B) : Subalgebra k B where
  carrier := {b | powerHom k B n b ∈ S}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change powerHom k B n (x + y) ∈ S
    rw [map_add]
    exact S.add_mem hx hy
  mul_mem' := by
    intro x y hx hy
    change powerHom k B n (x * y) ∈ S
    rw [map_mul]
    exact S.mul_mem hx hy
  algebraMap_mem' c := by
    change powerHom k B n (algebraMap k B c) ∈ S
    rw [powerHom_apply, ← map_pow]
    exact S.algebraMap_mem _

/-- For the monogenic algebra, the image is the entire power
range. The perfect scalar closure does not enlarge that range. -/
theorem powerRange_eq_adjoin (r : B) (n : ℕ)
    (hs : Function.Surjective (Polynomial.aeval r : Polynomial k →ₐ[k] B)) :
    powerRange k B n = Algebra.adjoin k ({r ^ (2 ^ n)} : Set B) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨b, rfl⟩ := hx
    let D := Algebra.adjoin k ({r ^ (2 ^ n)} : Set B)
    let S := powerPreimage k B n D
    have hrS : r ∈ S := by
      change powerHom k B n r ∈ D
      rw [powerHom_apply]
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    let rS : S := ⟨r, hrS⟩
    have he : S.val.comp (Polynomial.aeval rS) = Polynomial.aeval r := by
      apply Polynomial.algHom_ext
      simp [rS]
    obtain ⟨p, hp⟩ := hs b
    have hb : b ∈ S := by
      rw [← hp, ← AlgHom.congr_fun he p]
      exact (Polynomial.aeval rS p).property
    exact hb
  · exact adjoin_le_powerRange k B r n

/-- A whole nilradical bound makes the power range reduced. -/
theorem powerRange_reduced (n : ℕ) (hn : nilradical B ^ (2 ^ n) = ⊥) :
    IsReduced (powerRange k B n) where
  eq_zero x hx := by
    apply Subtype.val_injective
    obtain ⟨y, hy⟩ := x.property
    have hx' : IsNilpotent (x : B) := hx.map (powerRange k B n).val.toRingHom
    obtain ⟨m, hm⟩ := hx'
    have hny : IsNilpotent y := ⟨(2 ^ n) * m, by
      rw [pow_mul, ← powerHom_apply k B n, hy]
      exact hm⟩
    have hmem : y ^ (2 ^ n) ∈ nilradical B ^ (2 ^ n) :=
      Ideal.pow_mem_pow (mem_nilradical.mpr hny) _
    rw [hn] at hmem
    have hz : y ^ (2 ^ n) = 0 := hmem
    exact (hy.symm.trans (powerHom_apply k B n y)).trans hz

/-- The adjoin image is reduced. No quotient or reduction replaces it. -/
theorem adjoin_reduced (r : B) (n : ℕ) (hn : nilradical B ^ (2 ^ n) = ⊥) :
    IsReduced (Algebra.adjoin k ({r ^ (2 ^ n)} : Set B)) := by
  letI := powerRange_reduced k B n hn
  let f := Subalgebra.inclusion (adjoin_le_powerRange k B r n)
  constructor
  intro x hx
  apply Subtype.val_injective
  have hz : (f x : powerRange k B n) = 0 := IsNilpotent.eq_zero (hx.map f.toRingHom)
  exact congrArg (fun z : powerRange k B n => (z : B)) hz

/-- Finite algebra geometry supplies the whole nilradical power bound internally. -/
theorem exists_reduced_image [Module.Finite k B] :
    ∃ n : ℕ, ∀ r : B, IsReduced (Algebra.adjoin k ({r ^ (2 ^ n)} : Set B)) := by
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  obtain ⟨m, hm⟩ := IsNoetherianRing.isNilpotent_nilradical B
  have bound : ∀ t : ℕ, t ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hp : 0 < 2 ^ t := pow_pos (by decide) _
      rw [pow_succ]
      omega
  have hle : m ≤ 2 ^ m := bound m
  have hn : nilradical B ^ (2 ^ m) = ⊥ :=
    pow_eq_zero_of_le hle hm
  exact ⟨m, fun r => adjoin_reduced k B r m hn⟩

/-- Reduced finite algebras over the same perfect field are genuinely etale. -/
theorem etale_of_finite_reduced [Module.Finite k B] [IsReduced B] : Algebra.Etale k B := by
  letI : PerfectField k := PerfectRing.toPerfectField k 2
  letI : IsArtinianRing B := isArtinian_of_tower k inferInstance
  letI (I : MaximalSpectrum B) : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  apply (Algebra.Etale.iff_exists_algEquiv_prod k B).mpr
  exact ⟨MaximalSpectrum B, inferInstance, fun I => B ⧸ I.asIdeal,
    inferInstance, inferInstance, (IsArtinianRing.equivPi B).restrictScalars k,
    fun I => ⟨inferInstance, inferInstance⟩⟩

end LocalDensityMass.PerfectPowerImageReduced
