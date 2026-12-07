import LocalDensityMass.Foundations.Smoothness.LocalCotangentCriterion
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Dual-number tangent lifts imply smoothness (algebra form)

For an algebraically closed field `K` and smooth `K`-algebras `A → B`, if every
`K`-point `x : B → K` and every dual-number tangent `p : A → K[ε]` over `x`
lift to `q : B → K[ε]`, then `B` is smooth over `A`. No surjectivity and no
arbitrary square-zero lifting is assumed.
-/

open TensorProduct KaehlerDifferential IsLocalRing

namespace LocalDensityMass.Foundations.Smoothness

universe u v w

section Point

variable {K : Type u} {B : Type w} [Field K] [CommRing B] [Algebra K B]

/-- Nullstellensatz form used here: a maximal ideal of a finite-type algebra
over an algebraically closed field is the kernel of a `K`-point. -/
theorem exists_algHom_ker_eq_of_isMaximal [IsAlgClosed K] [Algebra.FiniteType K B]
    (m : Ideal B) [m.IsMaximal] : ∃ x : B →ₐ[K] K, RingHom.ker (x : B →+* K) = m := by
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  have : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  have hb : Function.Bijective (algebraMap K (B ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : K ≃ₐ[K] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId K _) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m), ?_⟩
  ext b
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

end Point

variable {K : Type u} {A : Type v} {B : Type w} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

variable (K A B) in
/-- All-`K`-point dual-number tangent lifting for `A → B`. -/
def DualNumberLifts : Prop :=
  ∀ (x : B →ₐ[K] K) (p : A →ₐ[K] DualNumber K),
    (TrivSqZeroExt.fstHom K K K).comp p = x.comp (IsScalarTower.toAlgHom K A B) →
    ∃ q : B →ₐ[K] DualNumber K,
      (TrivSqZeroExt.fstHom K K K).comp q = x ∧ q.comp (IsScalarTower.toAlgHom K A B) = p

/-- The algebra map `A → K[ε]` of a derivation at a point. -/
def dualNumberOfDerivation [Algebra A K] [IsScalarTower K A K] (D : Derivation K A K) :
    A →ₐ[K] DualNumber K where
  toFun a := TrivSqZeroExt.inl (algebraMap A K a) + TrivSqZeroExt.inr (D a)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, Algebra.smul_def]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_comm, add_left_comm]
  commutes' k := by
    ext
    · simp [← IsScalarTower.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [TrivSqZeroExt.algebraMap_eq_inl]

@[simp] theorem dualNumberOfDerivation_fst [Algebra A K] [IsScalarTower K A K]
    (D : Derivation K A K) (a : A) :
    (dualNumberOfDerivation D a).fst = algebraMap A K a := by
  simp [dualNumberOfDerivation]

@[simp] theorem dualNumberOfDerivation_snd [Algebra A K] [IsScalarTower K A K]
    (D : Derivation K A K) (a : A) :
    (dualNumberOfDerivation D a).snd = D a := by
  simp [dualNumberOfDerivation]

/-- Pointwise step: dual-number lifts at `x` give smoothness at its kernel. -/
theorem isSmoothAt_ker_of_dualNumberLifts
    [Algebra.FormallySmooth K A] [Algebra.EssFiniteType K A]
    [Algebra.FormallySmooth K B] [Algebra.EssFiniteType K B]
    (h : DualNumberLifts K A B) (x : B →ₐ[K] K) :
    letI : (RingHom.ker (x : B →+* K)).IsPrime := RingHom.ker_isPrime _
    Algebra.IsSmoothAt A (RingHom.ker (x : B →+* K)) := by
  have : (RingHom.ker (x : B →+* K)).IsPrime := RingHom.ker_isPrime _
  set m := RingHom.ker (x : B →+* K) with hm_def
  let S := Localization.AtPrime m
  have hunit : ∀ y : m.primeCompl, IsUnit ((x : B →+* K) y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 => y.2 (RingHom.mem_ker.mpr h0)
  let xS : S →+* K := IsLocalization.lift (M := m.primeCompl) hunit
  have hxS : ∀ b : B, xS (algebraMap B S b) = x b := fun b =>
    IsLocalization.lift_eq (M := m.primeCompl) hunit b
  let : Algebra S K := xS.toAlgebra
  let : Algebra A K := (xS.comp (algebraMap A S)).toAlgebra
  have hAK : ∀ a : A, algebraMap A K a = x (algebraMap A B a) := by
    intro a
    change xS (algebraMap A S a) = _
    rw [IsScalarTower.algebraMap_apply A B S, hxS]
  have : IsScalarTower A S K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K S K := .of_algebraMap_eq fun k => by
    change k = xS (algebraMap K S k)
    rw [IsScalarTower.algebraMap_apply K B S, hxS, AlgHom.commutes, Algebra.algebraMap_self_apply]
  have : IsScalarTower K A K := .of_algebraMap_eq fun k => by
    rw [hAK, ← IsScalarTower.algebraMap_apply, AlgHom.commutes, Algebra.algebraMap_self_apply]
  have : Algebra.EssFiniteType K S := by
    have : Algebra.EssFiniteType B S := .of_isLocalization _ m.primeCompl
    exact .comp K B S
  apply formallySmooth_of_injective_field (R := K) (A := A) (S := S) K
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.algebraMap_toAlgebra]
    rw [hxS]
    exact RingHom.mem_ker.mp hb
  · apply injective_lTensor_of_derivation_lift
    intro D
    let p := dualNumberOfDerivation D
    have hp : (TrivSqZeroExt.fstHom K K K).comp p = x.comp (IsScalarTower.toAlgHom K A B) := by
      ext a
      simp [p, hAK]
    obtain ⟨q, hq1, hq2⟩ := h x p hp
    have hqfst : ∀ b, (q b).fst = x b := fun b => congr($hq1 b)
    have hqunit : ∀ y : m.primeCompl, IsUnit ((q : B →+* DualNumber K) y) := fun y => by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      simpa [hqfst] using hunit y
    let qS : S →+* DualNumber K := IsLocalization.lift (M := m.primeCompl) hqunit
    have hqS : ∀ b : B, qS (algebraMap B S b) = q b := fun b =>
      IsLocalization.lift_eq (M := m.primeCompl) hqunit b
    have hfst : ∀ s : S, (qS s).fst = xS s := by
      have : (TrivSqZeroExt.fstHom K K K : DualNumber K →+* K).comp qS = xS := by
        apply IsLocalization.ringHom_ext m.primeCompl
        ext b
        simp [hqS, hxS, hqfst]
      exact fun s => congr($this s)
    let Dlin : S →ₗ[K] K :=
      { toFun := fun s => (qS s).snd
        map_add' := fun s t => by simp
        map_smul' := fun k s => by
          rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K B S, hqS,
            AlgHom.commutes]
          simp [TrivSqZeroExt.algebraMap_eq_inl] }
    refine ⟨Derivation.mk' Dlin fun s t => ?_, fun a => ?_⟩
    · simp only [Dlin, LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul,
        hfst, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, RingHom.id_apply]
      ring
    · change (qS (algebraMap A S a)).snd = D a
      rw [IsScalarTower.algebraMap_apply A B S, hqS]
      have := congr($hq2 a)
      simp only [AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom'] at this
      rw [this]
      simp [p]

/-- Algebra form of the dual-number tangent criterion. -/
theorem smooth_of_dualNumberLifts [IsAlgClosed K]
    [Algebra.Smooth K A] [Algebra.Smooth K B] (h : DualNumberLifts K A B) :
    Algebra.Smooth A B := by
  have : Algebra.FinitePresentation A B :=
    .of_restrict_scalars_finitePresentation K A B
  refine ⟨?_, this⟩
  rw [← Algebra.smoothLocus_eq_univ_iff]
  by_contra hne
  have hclosed : IsClosed (Algebra.smoothLocus A B)ᶜ :=
    Algebra.isOpen_smoothLocus.isClosed_compl
  obtain ⟨p, hp⟩ : ((Algebra.smoothLocus A B)ᶜ).Nonempty := Set.nonempty_compl.mpr hne
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  obtain ⟨x, hx⟩ := exists_algHom_ker_eq_of_isMaximal (K := K) m
  subst hx
  let M : PrimeSpectrum B := ⟨_, hm.isPrime⟩
  have hspec : p ⤳ M := (PrimeSpectrum.le_iff_specializes p M).mp hpm
  have hM : M ∈ (Algebra.smoothLocus A B)ᶜ := hclosed.stableUnderSpecialization hspec hp
  exact hM (isSmoothAt_ker_of_dualNumberLifts h x)

end LocalDensityMass.Foundations.Smoothness
