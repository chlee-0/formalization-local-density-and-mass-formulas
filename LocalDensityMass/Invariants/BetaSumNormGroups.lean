import LocalDensityMass.Lattice.JordanScalarNormWeight
import LocalDensityMass.Foundations.LocalFields.SignedValuation
import LocalDensityMass.Foundations.GroupSchemes.SquareApproximation
import Mathlib.RingTheory.Localization.Integer

/-! Arithmetic for `lem:beta-sum-norm-groups`. The norm groups use the Gram form on
A-submodules of F^n, including fractional lattices. -/

noncomputable section
namespace LocalDensityMass.BasedLattice
namespace BetaSum

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- Scalar multiplication on the generic coordinate space, A-linearly. -/
def vectorMul (c : F) : (Fin n → F) →ₗ[A] (Fin n → F) where
  toFun x := c • x
  map_add' x y := smul_add c x y
  map_smul' a x := smul_comm c a x

/-- Multiplication in F, retaining the A-module structure. -/
def fieldMul (c : F) : F →ₗ[A] F where
  toFun z := c * z
  map_add' x y := mul_add c x y
  map_smul' a x := by simp [Algebra.smul_def]; ring

def scale (S : Submodule A (Fin n → F)) : Submodule A F :=
  Submodule.span A (Set.range (fun p : S × S => L.genericPairing p.1 p.2))

def norm (S : Submodule A (Fin n → F)) : Submodule A F :=
  Submodule.span A (Set.range (fun x : S => L.genericPairing x x))

theorem pairing_mem_scale (S : Submodule A (Fin n → F)) (x y : S) :
    L.genericPairing x y ∈ scale L S := Submodule.subset_span ⟨(x,y), rfl⟩

/-- Q(S)+2 scale(S); additive closure follows from the polar. -/
def normGroup (S : Submodule A (Fin n → F)) : AddSubgroup F where
  carrier := {z | ∃ x : S, ∃ b ∈ scale L S,
    z = L.genericPairing x x + 2*b}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨x,c,hc,rfl⟩ ⟨y,d,hd,rfl⟩
    refine ⟨x+y, c+d-L.genericPairing x y,
      (scale L S).sub_mem ((scale L S).add_mem hc hd)
        (pairing_mem_scale L S x y), ?_⟩
    have hs := L.genericPairing_symmetric.eq y x
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    rw [hs]
    ring
  neg_mem' := by
    rintro a ⟨x,b,hb,rfl⟩
    refine ⟨x, -L.genericPairing x x-b,
      (scale L S).sub_mem ((scale L S).neg_mem (pairing_mem_scale L S x x)) hb, ?_⟩
    ring

theorem scale_scalar (S : Submodule A (Fin n → F)) (c : F) :
    scale L (S.map (vectorMul c)) = (scale L S).map (fieldMul (c^2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    obtain ⟨a,ha,hax⟩ := x.property
    obtain ⟨b,hb,hby⟩ := y.property
    refine ⟨L.genericPairing a b, pairing_mem_scale L S ⟨a,ha⟩ ⟨b,hb⟩, ?_⟩
    change c^2 * L.genericPairing a b = L.genericPairing x y
    rw [← hax, ← hby]
    simp [vectorMul, fieldMul, pow_two, mul_assoc, mul_left_comm]
  · rw [scale, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨x,y⟩,rfl⟩,rfl⟩
    have h := pairing_mem_scale L (S.map (vectorMul c))
      ⟨vectorMul c x, ⟨x,x.property,rfl⟩⟩ ⟨vectorMul c y, ⟨y,y.property,rfl⟩⟩
    simpa [vectorMul, fieldMul, pow_two, mul_assoc, mul_left_comm] using h

theorem norm_scalar (S : Submodule A (Fin n → F)) (c : F) :
    norm L (S.map (vectorMul c)) = (norm L S).map (fieldMul (c^2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha,hax⟩ := x.property
    refine ⟨L.genericPairing a a, Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩, ?_⟩
    change c^2 * L.genericPairing a a = L.genericPairing x x
    rw [← hax]
    simp [vectorMul, fieldMul, pow_two, mul_assoc, mul_left_comm]
  · rw [norm, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    have h : L.genericPairing (vectorMul c x) (vectorMul c x) ∈
        norm L (S.map (vectorMul c)) :=
      Submodule.subset_span ⟨⟨vectorMul c x, ⟨x,x.property,rfl⟩⟩, rfl⟩
    simpa [vectorMul, fieldMul, pow_two, mul_assoc, mul_left_comm] using h

/-- Quadratic transport of the norm group, with no assumed transport. -/
theorem normGroup_scalar (S : Submodule A (Fin n → F)) (c : F) :
    normGroup L (S.map (vectorMul c)) =
      (normGroup L S).map (fieldMul (A := A) (c^2)).toAddMonoidHom := by
  ext z
  constructor
  · rintro ⟨x,b,hb,rfl⟩
    obtain ⟨a,ha,hax⟩ := x.property
    rw [scale_scalar] at hb
    obtain ⟨d,hd,rfl⟩ := hb
    refine ⟨L.genericPairing a a + 2*d, ⟨⟨a,ha⟩,d,hd,rfl⟩, ?_⟩
    rw [← hax]
    simp [vectorMul, fieldMul, pow_two]
    ring
  · rintro ⟨_,⟨x,b,hb,rfl⟩,rfl⟩
    refine ⟨⟨vectorMul c x, ⟨x,x.property,rfl⟩⟩, fieldMul (A := A) (c^2) b, ?_, ?_⟩
    · rw [scale_scalar]
      exact ⟨b,hb,rfl⟩
    · simp [vectorMul, fieldMul, pow_two]
      ring

/-- The largest A-submodule in the generic norm group. -/
def core (S : Submodule A (Fin n → F)) : Submodule A F where
  carrier := {z | ∀ a : A, a • z ∈ normGroup L S}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy a
    simpa [smul_add] using (normGroup L S).add_mem (hx a) (hy a)
  smul_mem' := by
    intro a z hz b
    simpa [mul_smul] using hz (b*a)

/-- Source weight, with the same factor 2 and uniformizer. -/
def weight (S : Submodule A (Fin n → F)) (π : A) : Submodule A F :=
  (scale L S).map (fieldMul 2) ⊔ (core L S).map (fieldMul (algebraMap A F π))

theorem mem_normGroup_scalar_iff (S : Submodule A (Fin n → F))
    (c : F) (hc : c ≠ 0) (z : F) :
    c^2*z ∈ normGroup L (S.map (vectorMul c)) ↔ z ∈ normGroup L S := by
  rw [normGroup_scalar]
  constructor
  · rintro ⟨w,hw,he⟩
    change c^2*w = c^2*z at he
    exact (mul_left_cancel₀ (pow_ne_zero 2 hc) he) ▸ hw
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem core_scalar (S : Submodule A (Fin n → F)) (c : F) (hc : c ≠ 0) :
    core L (S.map (vectorMul c)) = (core L S).map (fieldMul (c^2)) := by
  ext z
  constructor
  · intro hz
    let w := (c^2)⁻¹*z
    have hwz : c^2*w = z := by dsimp [w]; field_simp
    refine ⟨w,?_,hwz⟩
    intro a
    apply (mem_normGroup_scalar_iff L S c hc (a • w)).mp
    have h := hz a
    rw [← hwz] at h
    simpa [Algebra.smul_def, mul_left_comm] using h
  · rintro ⟨w,hw,rfl⟩ a
    have h := (mem_normGroup_scalar_iff L S c hc (a • w)).mpr (hw a)
    simpa [fieldMul, Algebra.smul_def, mul_left_comm] using h

theorem weight_scalar (S : Submodule A (Fin n → F))
    (π : A) (c : F) (hc : c ≠ 0) :
    weight L (S.map (vectorMul c)) π = (weight L S π).map (fieldMul (c^2)) := by
  rw [weight, scale_scalar, core_scalar L S c hc, weight, Submodule.map_sup]
  congr 1 <;> rw [← Submodule.map_comp, ← Submodule.map_comp] <;>
    congr 1 <;> ext z <;> simp [fieldMul, mul_left_comm]

/-- The generic pairing span recovers the fractional scale. -/
theorem scale_integral (S : Submodule A (Fin n → A)) :
    scale L (S.map L.integralEmbedding) =
      (L.fractionalScale S : Submodule A F) := by
    rw [L.fractionalScale_span_generic]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y⟩,rfl⟩
      obtain ⟨a,ha,hax⟩ := x.property
      obtain ⟨b,hb,hby⟩ := y.property
      change L.genericPairing x y ∈ _
      rw [← hax, ← hby]
      exact Submodule.subset_span ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact pairing_mem_scale L (S.map L.integralEmbedding)
        ⟨L.integralEmbedding x, ⟨x,x.property,rfl⟩⟩
        ⟨L.integralEmbedding y, ⟨y,y.property,rfl⟩⟩

/-- On embedded integral lattices the generic group is the one. -/
theorem normGroup_integral (S : Submodule A (Fin n → A)) :
    normGroup L (S.map L.integralEmbedding) = L.fractionalNormGroup S := by
  have hs := scale_integral L S
  have hQ (a : Fin n → A) :
      L.genericPairing (L.integralEmbedding a) (L.integralEmbedding a) =
        algebraMap A F (L.Q a) := L.generic_norm_algebraMap a
  ext z
  rw [L.mem_fractionalNormGroup_source]
  constructor
  · rintro ⟨x,b,hb,hz⟩
    obtain ⟨a,ha,hax⟩ := x.property
    refine ⟨⟨a,ha⟩,b,?_,?_⟩
    · change b ∈ (L.fractionalScale S : Submodule A F)
      rw [← hs]
      exact hb
    · rw [← hax] at hz
      exact (hQ a) ▸ hz
  · rintro ⟨x,b,hb,hz⟩
    refine ⟨⟨L.integralEmbedding x, ⟨x,x.property,rfl⟩⟩,b,by rw [hs]; exact hb, ?_⟩
    change z = L.genericPairing (L.integralEmbedding x) (L.integralEmbedding x) + 2*b
    rw [hQ]
    exact hz

theorem core_integral (S : Submodule A (Fin n → A)) :
    core L (S.map L.integralEmbedding) =
      (L.fractionalNormGroupCore S : Submodule A F) := by
  ext z
  constructor
  · intro hz
    have hJ : FractionalIdeal.spanSingleton (nonZeroDivisors A) z ≤
        L.fractionalNormGroupCore S := by
      apply (L.fractionalIdeal_le_normGroupCore_iff S _).mpr
      intro w hw
      obtain ⟨a,rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hw
      rw [← normGroup_integral]
      exact hz a
    exact hJ (FractionalIdeal.mem_spanSingleton_self _ _)
  · intro hz a
    rw [normGroup_integral]
    exact L.fractionalNormGroupCore_le_normGroup S _
      ((L.fractionalNormGroupCore S : Submodule A F).smul_mem a hz)

theorem map_fieldMul_fractionalIdeal (I : FractionalIdeal (nonZeroDivisors A) F) (c : F) :
    (I : Submodule A F).map (fieldMul c) =
      ((FractionalIdeal.spanSingleton (nonZeroDivisors A) c * I :
        FractionalIdeal (nonZeroDivisors A) F) : Submodule A F) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨w,hw,rfl⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hz
    exact ⟨w,hw,rfl⟩

theorem weight_integral (S : Submodule A (Fin n → A)) (π : A) :
    weight L (S.map L.integralEmbedding) π =
      (L.fractionalWeight S π : Submodule A F) := by
  rw [weight, scale_integral, core_integral, map_fieldMul_fractionalIdeal,
    map_fieldMul_fractionalIdeal, L.fractionalWeight_source]
  rw [FractionalIdeal.coe_add, Submodule.add_eq_sup]

theorem norm_integral (S : Submodule A (Fin n → A)) :
    norm L (S.map L.integralEmbedding) = (L.fractionalNorm S : Submodule A F) := by
  rw [L.fractionalNorm_span_generic]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha,hax⟩ := x.property
    change L.genericPairing x x ∈ _
    rw [← hax]
    exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span
      ⟨⟨L.integralEmbedding x, ⟨x,x.property,rfl⟩⟩,rfl⟩

/-- Every finite generic lattice can be made coordinate-integral by an
nonzero scalar from A. No integrality or transport certificate is an input. -/
theorem exists_integral_scalar (S : Submodule A (Fin n → F)) (hS : S.FG) :
    ∃ a : A, a ≠ 0 ∧ S.map (vectorMul (algebraMap A F a)) ≤ L.embeddedLattice := by
  classical
  obtain ⟨s,hs⟩ := hS
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A) (fun p : s × Fin n => (p.1.val) p.2)
  refine ⟨a, nonZeroDivisors.coe_ne_zero a, ?_⟩
  rw [← hs, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hcoord (j : Fin n) : ∃ b : A,
      algebraMap A F b = (algebraMap A F (a:A))*x j := by
    obtain ⟨b,hb⟩ := ha (⟨x,hx⟩,j)
    exact ⟨b, by simpa [Algebra.smul_def] using hb⟩
  choose b hb using hcoord
  exact ⟨b, funext hb⟩

theorem scale_le_one_of_integral (S : Submodule A (Fin n → F))
    (hS : S ≤ L.embeddedLattice) : scale L S ≤ (1 : Submodule A F) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  obtain ⟨a,ha⟩ := hS x.property
  obtain ⟨b,hb⟩ := hS y.property
  change L.genericPairing x y ∈ (1 : Submodule A F)
  rw [← ha, ← hb]
  exact Submodule.mem_one.mpr ⟨L.h a b, (L.generic_pairing_algebraMap a b).symm⟩

/-- Finite generation proves that the generic pairing span is fractional. -/
theorem isFractional_scale (S : Submodule A (Fin n → F)) (hS : S.FG) :
    IsFractional (nonZeroDivisors A) (scale L S) := by
  obtain ⟨a,ha,hi⟩ := exists_integral_scalar L S hS
  have haF : algebraMap A F a ≠ 0 :=
    fun hz => ha ((IsFractionRing.injective A F) (by simpa using hz))
  let I : FractionalIdeal (nonZeroDivisors A) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors A) ((algebraMap A F a)^2)⁻¹ * 1
  apply FractionalIdeal.isFractional_of_le (J := I)
  intro z hz
  apply FractionalIdeal.mem_singleton_mul.mpr
  refine ⟨(algebraMap A F a)^2*z,?_,?_⟩
  · apply (FractionalIdeal.mem_one_iff (nonZeroDivisors A)).mpr
    apply Submodule.mem_one.mp
    apply scale_le_one_of_integral L _ hi
    rw [scale_scalar]
    exact ⟨z,hz,rfl⟩
  · field_simp

theorem norm_le_scale (S : Submodule A (Fin n → F)) : norm L S ≤ scale L S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact pairing_mem_scale L S x x

theorem normGroup_le_scale (S : Submodule A (Fin n → F)) :
    ∀ z ∈ normGroup L S, z ∈ scale L S := by
  rintro z ⟨x,b,hb,rfl⟩
  apply (scale L S).add_mem (pairing_mem_scale L S x x)
  simpa only [Algebra.smul_def, map_ofNat] using (scale L S).smul_mem (2:A) hb

theorem core_le_scale (S : Submodule A (Fin n → F)) : core L S ≤ scale L S := by
  intro z hz
  exact normGroup_le_scale L S z (by simpa using hz 1)

theorem weight_le_scale (S : Submodule A (Fin n → F)) (π : A) :
    weight L S π ≤ scale L S := by
  apply sup_le
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [fieldMul, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_ofNat]
      using (scale L S).smul_mem (2:A) hz
  · rintro _ ⟨z,hz,rfl⟩
    simpa [fieldMul, Algebra.smul_def] using
      (scale L S).smul_mem π (core_le_scale L S hz)

/-- The fractional scale, with its denominator derived from the lattice. -/
def actualScale (S : Submodule A (Fin n → F)) (hS : S.FG) :
    FractionalIdeal (nonZeroDivisors A) F := ⟨scale L S, isFractional_scale L S hS⟩

def actualNorm (S : Submodule A (Fin n → F)) (hS : S.FG) :
    FractionalIdeal (nonZeroDivisors A) F :=
  ⟨norm L S, FractionalIdeal.isFractional_of_le
    (J := actualScale L S hS) (norm_le_scale L S)⟩

def actualWeight (S : Submodule A (Fin n → F)) (hS : S.FG) (π : A) :
    FractionalIdeal (nonZeroDivisors A) F :=
  ⟨weight L S π, FractionalIdeal.isFractional_of_le
    (J := actualScale L S hS) (weight_le_scale L S π)⟩

theorem actualNorm_scalar (S : Submodule A (Fin n → F)) (hS : S.FG) (c : F) :
    actualNorm L (S.map (vectorMul c)) (hS.map (vectorMul c)) =
      FractionalIdeal.spanSingleton (nonZeroDivisors A) (c^2) * actualNorm L S hS := by
  apply FractionalIdeal.coeToSubmodule_injective
  change norm L (S.map (vectorMul c)) =
    ((FractionalIdeal.spanSingleton (nonZeroDivisors A) (c^2) * actualNorm L S hS :
      FractionalIdeal (nonZeroDivisors A) F) : Submodule A F)
  rw [← map_fieldMul_fractionalIdeal]
  exact norm_scalar L S c

theorem actualWeight_scalar (S : Submodule A (Fin n → F)) (hS : S.FG)
    (π : A) (c : F) (hc : c ≠ 0) :
    actualWeight L (S.map (vectorMul c)) (hS.map (vectorMul c)) π =
      FractionalIdeal.spanSingleton (nonZeroDivisors A) (c^2) * actualWeight L S hS π := by
  apply FractionalIdeal.coeToSubmodule_injective
  change weight L (S.map (vectorMul c)) π =
    ((FractionalIdeal.spanSingleton (nonZeroDivisors A) (c^2) * actualWeight L S hS π :
      FractionalIdeal (nonZeroDivisors A) F) : Submodule A F)
  rw [← map_fieldMul_fractionalIdeal]
  exact weight_scalar L S π c hc

variable [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)

theorem actualNorm_integral (S : Submodule A (Fin n → A))
    (hS : (S.map L.integralEmbedding).FG) :
    actualNorm L (S.map L.integralEmbedding) hS = L.fractionalNorm S := by
  apply FractionalIdeal.coeToSubmodule_injective
  exact norm_integral L S

theorem actualWeight_integral (S : Submodule A (Fin n → A))
    (hS : (S.map L.integralEmbedding).FG) :
    actualWeight L (S.map L.integralEmbedding) hS π = L.fractionalWeight S π := by
  apply FractionalIdeal.coeToSubmodule_injective
  exact weight_integral L S π

/-- Norm-ideal values shift by 2t; zero ideals retain infinity. -/
theorem actualNorm_value_shift (S : Submodule A (Fin n → F)) (hS : S.FG) (t : ℤ) :
    DVR.fractionalValue π hπ
      (actualNorm L (S.map (vectorMul ((algebraMap A F π)^t)))
        (hS.map (vectorMul ((algebraMap A F π)^t)))) =
      ((2*t : ℤ) : WithTop ℤ) + DVR.fractionalValue π hπ (actualNorm L S hS) := by
  rw [actualNorm_scalar L S hS ((algebraMap A F π)^t), DVR.fractionalValue_mul, DVR.fractionalValue_principal,
    pow_two, DVR.value_mul, DVR.value_uniformizer_zpow]
  congr 1
  rw [← WithTop.coe_add]
  congr 1
  ring

/-- Source weight values have the same quadratic shift, with infinity
preserved. No valuation or weight-transport premise is supplied. -/
theorem actualWeight_value_shift (S : Submodule A (Fin n → F)) (hS : S.FG) (t : ℤ) :
    DVR.fractionalValue π hπ
      (actualWeight L (S.map (vectorMul ((algebraMap A F π)^t)))
        (hS.map (vectorMul ((algebraMap A F π)^t))) π) =
      ((2*t : ℤ) : WithTop ℤ) + DVR.fractionalValue π hπ (actualWeight L S hS π) := by
  have hπF : algebraMap A F π ≠ 0 :=
    fun hz => hπ.ne_zero ((IsFractionRing.injective A F) (by simpa using hz))
  rw [actualWeight_scalar L S hS π _ (zpow_ne_zero t hπF),
    DVR.fractionalValue_mul, DVR.fractionalValue_principal,
    pow_two, DVR.value_mul, DVR.value_uniformizer_zpow]
  congr 1
  rw [← WithTop.coe_add]
  congr 1
  ring

include hπ in
/-- The clearing scalar can be the uniformizer to a natural power.
Its unit factor is removed inside the integral coordinate lattice. -/
theorem exists_integral_uniformizer_power (S : Submodule A (Fin n → F)) (hS : S.FG) :
    ∃ t : ℕ, S.map (vectorMul ((algebraMap A F π)^t)) ≤ L.embeddedLattice := by
  obtain ⟨a,ha,hi⟩ := exists_integral_scalar L S hS
  obtain ⟨t,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  refine ⟨t, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have h := (L.embeddedLattice).smul_mem ((u⁻¹:Aˣ):A)
    (hi ⟨x,hx,rfl⟩)
  have he : ((u⁻¹:Aˣ):A) • vectorMul (A := A) (algebraMap A F a) x =
      vectorMul (A := A) ((algebraMap A F π)^t) x := by
    ext j
    simp only [vectorMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, Algebra.smul_def]
    change algebraMap A F ((u⁻¹:Aˣ):A) * (algebraMap A F a * x j) =
      (algebraMap A F π)^t * x j
    rw [hu, map_mul, map_pow]
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    simp
  exact he ▸ h

include hπ in
/-- A finite fractional lattice has an integral preimage after scaling.
Both the integer t and the integral submodule are derived. -/
theorem exists_integral_realization (S : Submodule A (Fin n → F)) (hS : S.FG) :
    ∃ t : ℕ, ∃ T : Submodule A (Fin n → A),
      S.map (vectorMul ((algebraMap A F π)^t)) = T.map L.integralEmbedding := by
  obtain ⟨t,ht⟩ := exists_integral_uniformizer_power L π hπ S hS
  let U := S.map (vectorMul ((algebraMap A F π)^t))
  refine ⟨t, U.comap L.integralEmbedding, ?_⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy⟩ := ht hx
    refine ⟨y,?_,hy⟩
    change L.integralEmbedding y ∈ S.map (vectorMul ((algebraMap A F π)^t))
    rw [hy]
    exact hx
  · rintro _ ⟨y,hy,rfl⟩
    exact hy

/-- Every signed valuation level shifts by twice the scalar exponent, including
negative levels. The value at zero remains infinity and is never a witness. -/
theorem normGroup_value_shift (S : Submodule A (Fin n → F)) (t r : ℤ) :
    (∃ z ∈ normGroup L (S.map (vectorMul ((algebraMap A F π)^t))),
      DVR.value π hπ z = (r : WithTop ℤ)) ↔
    ∃ z ∈ normGroup L S, DVR.value π hπ z = ((r-2*t : ℤ) : WithTop ℤ) := by
  have hv (z : F) :
      DVR.value π hπ (((algebraMap A F π)^t)^2*z) = (r : WithTop ℤ) ↔
        DVR.value π hπ z = ((r-2*t : ℤ) : WithTop ℤ) := by
    rw [pow_two, DVR.value_mul, DVR.value_mul, DVR.value_uniformizer_zpow]
    by_cases hz : z = 0
    · simp only [hz, DVR.value_zero, WithTop.add_top, WithTop.top_ne_coe]
    · rw [DVR.value, if_neg hz]
      simp only [← WithTop.coe_add, WithTop.coe_inj]
      omega
  rw [normGroup_scalar]
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,hvz⟩
    exact ⟨z,hz,(hv z).mp hvz⟩
  · rintro ⟨z,hz,hvz⟩
    exact ⟨_,⟨z,hz,rfl⟩,(hv z).mpr hvz⟩

variable {κ : Type*} [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

/-- Signed integral stage of the source indicator. Norm generator and weight
specifications are the integral construction inputs, not transport or
indicator certificates. The general fractional stage must still transport the
norm and weight exponents, rather than restrict this declaration. -/
theorem integral_signed_value_criterion (D : DyadicBase A κ)
    (S : Submodule A (Fin n → A)) (ν ω : ℕ) (u : Aˣ)
    (ha : L.IsNormGenerator S ((u : A)*D.uniformizer^ν))
    (hW : L.weightIdeal S D.uniformizer = Ideal.span {D.uniformizer^ω}) (r : ℤ) :
    (∃ z ∈ L.fractionalNormGroup S,
      DVR.value D.uniformizer D.uniformizer_irreducible z = (r : WithTop ℤ)) ↔
      (ω : ℤ) ≤ r ∨ ((ν : ℤ) ≤ r ∧ (r-(ν:ℤ))%2 = 0) := by
  have hN : L.normIdeal S = Ideal.span {D.uniformizer^ν} := by
    rw [← ha.2, Ideal.span_singleton_mul_left_unit u.isUnit]
  have hνω : ν ≤ ω := by
    apply (DVR.span_pow_le_span_pow_iff D.uniformizer
      D.uniformizer_irreducible ω ν).mp
    rw [← hW, ← hN]
    exact L.weightIdeal_le_normIdeal S D.uniformizer
  cases r with
  | ofNat k =>
    have hnat :
        (∃ z ∈ L.fractionalNormGroup S,
          DVR.value D.uniformizer D.uniformizer_irreducible z = (Int.ofNat k : WithTop ℤ)) ↔
        ∃ b ∈ L.normGroup S, IsDiscreteValuationRing.addVal A b = (k : ℕ∞) := by
      constructor
      · rintro ⟨z,hz,hv⟩
        obtain ⟨b,hb,rfl⟩ := (L.mem_fractionalNormGroup_iff S z).mp hz
        refine ⟨b,hb,?_⟩
        have hinj : Function.Injective Int.ofNat := Int.ofNat_injective
        apply WithTop.map_injective hinj
        exact (DVR.value_algebraMap D.uniformizer D.uniformizer_irreducible b).symm.trans hv
      · rintro ⟨b,hb,hv⟩
        refine ⟨algebraMap A F b,⟨b,hb,rfl⟩,?_⟩
        rw [DVR.value_algebraMap, hv]
        rfl
    rw [hnat, L.normGroup_valuation_criterion S D ν ω u ha hW k]
    have hk : (k:ℤ) = Int.ofNat k := rfl
    omega
  | negSucc k =>
    constructor
    · rintro ⟨z,hz,hv⟩
      obtain ⟨b,hb,rfl⟩ := (L.mem_fractionalNormGroup_iff S z).mp hz
      have hnon := (DVR.value_nonneg_iff_integral D.uniformizer
        D.uniformizer_irreducible (algebraMap A F b)).mpr
          ((FractionalIdeal.mem_one_iff (nonZeroDivisors A)).mpr ⟨b,rfl⟩)
      rw [hv] at hnon
      norm_cast at hnon
    · intro h
      omega

/-- Indicator with explicit finite norm value in the parity clause.
This formulation also treats zero ideals: infinity is never coerced to an integer. -/
def valueIndicator (ν ω : WithTop ℤ) (r : ℤ) : Prop :=
  ω ≤ (r : WithTop ℤ) ∨ ∃ v : ℤ, ν = (v : WithTop ℤ) ∧ v ≤ r ∧ (r-v)%2 = 0

theorem valueIndicator_translate (ν ω : WithTop ℤ) (d r : ℤ) :
    valueIndicator ((d : WithTop ℤ)+ν) ((d : WithTop ℤ)+ω) (r+d) ↔
      valueIndicator ν ω r := by
  induction ν using WithTop.recTopCoe <;> induction ω using WithTop.recTopCoe <;>
    simp [valueIndicator, ← WithTop.coe_add] <;> omega

/-- The accepted natural indicator determines all signed values of an integral norm group, including the zero-ideal case without truncating infinity. -/
theorem integral_valueIndicator (D : DyadicBase A κ)
    (S : Submodule A (Fin n → A)) (r : ℤ) :
    (∃ z ∈ L.fractionalNormGroup S,
      DVR.value D.uniformizer D.uniformizer_irreducible z = (r : WithTop ℤ)) ↔
      valueIndicator
        (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible (L.fractionalNorm S))
        (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
          (L.fractionalWeight S D.uniformizer)) r := by
  by_cases hN : L.normIdeal S = ⊥
  · have hW : L.weightIdeal S D.uniformizer = ⊥ :=
      le_bot_iff.mp (hN ▸ L.weightIdeal_le_normIdeal S D.uniformizer)
    have hn : DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
        (L.fractionalNorm S) = ⊤ := by simp [fractionalNorm, hN]
    have hw : DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
        (L.fractionalWeight S D.uniformizer) = ⊤ := by simp [fractionalWeight, hW]
    rw [hn,hw]
    apply iff_of_false ?_ (by simp [valueIndicator])
    rintro ⟨z,hz,hv⟩
    obtain ⟨b,hb,rfl⟩ := (L.mem_fractionalNormGroup_iff S z).mp hz
    have hb0 : b = 0 := by
      have h := L.normGroup_le_normIdeal S hb
      rw [hN] at h
      exact h
    simpa only [hb0, map_zero, DVR.value_zero, WithTop.top_ne_coe] using hv
  · obtain ⟨x,hx⟩ := L.exists_represented_normGenerator S D.uniformizer
      D.uniformizer_irreducible hN
    have hx0 : L.Q x ≠ 0 := by
      intro hz
      apply hN
      rw [← hx.2,hz]
      simp
    obtain ⟨ν,u,hν⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      hx0 D.uniformizer_irreducible
    obtain ⟨ω,hω⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (L.weightIdeal_ne_bot_of_norm_ne_zero S D.uniformizer x hx0)
      D.uniformizer_irreducible
    have ha : L.IsNormGenerator S ((u:A)*D.uniformizer^ν) := hν ▸ hx
    have hnorm : L.normIdeal S = Ideal.span {D.uniformizer^ν} := by
      rw [← ha.2, Ideal.span_singleton_mul_left_unit u.isUnit]
    have hn : DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
        (L.fractionalNorm S) = ((ν:ℤ) : WithTop ℤ) := by
      rw [fractionalNorm, DVR.fractionalValue_coe, hnorm, DVR.idealExponent_span_pow]
      rfl
    have hw : DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
        (L.fractionalWeight S D.uniformizer) = ((ω:ℤ) : WithTop ℤ) := by
      rw [fractionalWeight, DVR.fractionalValue_coe, hω, DVR.idealExponent_span_pow]
      rfl
    rw [hn,hw]
    unfold valueIndicator
    have hbase := integral_signed_value_criterion L D S ν ω u ha hω r
    constructor
    · intro h
      rcases hbase.mp h with hωr | ⟨hνr,hpar⟩
      · exact Or.inl (WithTop.coe_le_coe.mpr hωr)
      · exact Or.inr ⟨(ν:ℤ),rfl,hνr,hpar⟩
    · intro h
      apply hbase.mpr
      rcases h with hωr | ⟨v,hv,hvr,hpar⟩
      · exact Or.inl (WithTop.coe_le_coe.mp hωr)
      · have he : (ν:ℤ) = v := WithTop.coe_inj.mp hv
        rw [← he] at hvr hpar
        exact Or.inr ⟨hvr,hpar⟩

/-- The norm-group indicator on every finite fractional lattice.
Integralization, norm/weight shifts and the witness transport are derived in the
proof. Every signed r is retained, and zero ideals keep infinite value. -/
theorem fractional_valueIndicator (D : DyadicBase A κ)
    (S : Submodule A (Fin n → F)) (hS : S.FG) (r : ℤ) :
    (∃ z ∈ normGroup L S,
      DVR.value D.uniformizer D.uniformizer_irreducible z = (r : WithTop ℤ)) ↔
      valueIndicator
        (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible (actualNorm L S hS))
        (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
          (actualWeight L S hS D.uniformizer)) r := by
  obtain ⟨t,T,hT⟩ := exists_integral_realization L D.uniformizer
    D.uniformizer_irreducible S hS
  have hn := actualNorm_value_shift L D.uniformizer D.uniformizer_irreducible S hS (t:ℤ)
  have hw := actualWeight_value_shift L D.uniformizer D.uniformizer_irreducible S hS (t:ℤ)
  simp only [zpow_natCast] at hn hw
  have hNormT : actualNorm L (S.map (vectorMul ((algebraMap A F D.uniformizer)^t)))
      (hS.map (vectorMul ((algebraMap A F D.uniformizer)^t))) = L.fractionalNorm T := by
    apply FractionalIdeal.coeToSubmodule_injective
    change norm L (S.map (vectorMul ((algebraMap A F D.uniformizer)^t))) =
      (L.fractionalNorm T : Submodule A F)
    rw [hT]
    exact norm_integral L T
  have hWeightT : actualWeight L (S.map (vectorMul ((algebraMap A F D.uniformizer)^t)))
      (hS.map (vectorMul ((algebraMap A F D.uniformizer)^t))) D.uniformizer =
      L.fractionalWeight T D.uniformizer := by
    apply FractionalIdeal.coeToSubmodule_injective
    change weight L (S.map (vectorMul ((algebraMap A F D.uniformizer)^t))) D.uniformizer =
      (L.fractionalWeight T D.uniformizer : Submodule A F)
    rw [hT]
    exact weight_integral L T D.uniformizer
  rw [hNormT] at hn
  rw [hWeightT] at hw
  have hg := normGroup_value_shift L D.uniformizer D.uniformizer_irreducible
    S (t:ℤ) (r+2*(t:ℤ))
  simp only [zpow_natCast, hT, normGroup_integral, add_sub_cancel_right] at hg
  rw [← hg, integral_valueIndicator L D T, hn, hw]
  exact valueIndicator_translate _ _ (2*(t:ℤ)) r

/-- Finite-exponent rendering of the same fractional criterion.
The two equalities only bind names to the values of the ideals. -/
theorem fractional_value_criterion (D : DyadicBase A κ)
    (S : Submodule A (Fin n → F)) (hS : S.FG) (ν ω r : ℤ)
    (hν : DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
      (actualNorm L S hS) = (ν : WithTop ℤ))
    (hω : DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
      (actualWeight L S hS D.uniformizer) = (ω : WithTop ℤ)) :
    (∃ z ∈ normGroup L S,
      DVR.value D.uniformizer D.uniformizer_irreducible z = (r : WithTop ℤ)) ↔
      ω ≤ r ∨ (ν ≤ r ∧ (r-ν)%2 = 0) := by
  rw [fractional_valueIndicator L D S hS r, hν, hω]
  simp [valueIndicator]

theorem signedExponent_min (a b : ℕ∞) :
    DVR.signedExponent (min a b) = min (DVR.signedExponent a) (DVR.signedExponent b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left ((DVR.signedExponent_le_iff a b).mpr h)]
  · rw [min_eq_right h, min_eq_right ((DVR.signedExponent_le_iff b a).mpr h)]

theorem signedExponent_add (a b : ℕ∞) :
    DVR.signedExponent (a+b) = DVR.signedExponent a + DVR.signedExponent b := by
  cases a using ENat.recTopCoe with
  | top =>
    rw [top_add]
    change (⊤ : WithTop ℤ) = ⊤ + DVR.signedExponent b
    exact (WithTop.top_add _).symm
  | coe a =>
    cases b using ENat.recTopCoe with
    | top =>
      rw [add_top]
      change (⊤ : WithTop ℤ) = DVR.signedExponent (a:ℕ∞) + ⊤
      exact (WithTop.add_top _).symm
    | coe b =>
      rw [← ENat.natCast_add]
      change (((a+b:ℕ):ℤ):WithTop ℤ) = ((a:ℤ):WithTop ℤ) + ((b:ℤ):WithTop ℤ)
      rw [← WithTop.coe_add]
      congr 1

theorem signedExponent_finset_inf {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    DVR.signedExponent (s.inf f) = s.inf (fun j => DVR.signedExponent (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha hs => rw [Finset.inf_insert, Finset.inf_insert, signedExponent_min, hs]

theorem signedExponent_finite_iInf {ι : Type*} [Fintype ι] (f : ι → ℕ∞) :
    DVR.signedExponent (⨅ j, f j) = Finset.univ.inf (fun j => DVR.signedExponent (f j)) := by
  have h : (⨅ j, f j) = Finset.univ.inf f := by simp [Finset.inf_eq_iInf]
  rw [h, signedExponent_finset_inf]

theorem normGenerator_signed_value (D : DyadicBase A κ)
    (S : Submodule A (Fin n → A)) (a : A) (ha : L.IsNormGenerator S a) :
    DVR.signedExponent (L.normExponent S D.uniformizer D.uniformizer_irreducible) =
      DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F a) := by
  rw [DVR.value_algebraMap, ha.valuation L S D.uniformizer D.uniformizer_irreducible]
  rfl

/-- The norm minimum, using the generators of the blocks. -/
def jordanNormMinimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) : WithTop ℤ :=
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  Finset.univ.inf (fun j => (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
    DVR.value D.uniformizer D.uniformizer_irreducible
      (algebraMap A F (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible j)))

/-- The source weight minimum with the normalized relative-error defect, whose
square value is infinity. Finite infima preserve every block. -/
def jordanWeightMinimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) (p : J.index) : WithTop ℤ :=
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  let b := J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible
  min (Finset.univ.inf (fun j => (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
      DVR.signedExponent (L.weightExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)))
    (Finset.univ.inf (fun j => (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
      DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j)) +
      DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible
        (algebraMap A F (b j) / algebraMap A F (b p))))

theorem jordan_norm_minimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) :
    DVR.signedExponent (L.normExponent (J.jordanScalarSum D k)
      D.uniformizer D.uniformizer_irreducible) = jordanNormMinimum L D J k := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  rw [J.jordanScalarSum_normExponent D k, signedExponent_finite_iInf]
  apply Finset.inf_congr rfl
  intro j hj
  rw [signedExponent_add, normGenerator_signed_value L D _ _
    (J.toFiniteModularAssembly.blockNormGenerator_spec D.uniformizer_irreducible j)]
  rfl

theorem jordan_weight_minimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) (p : J.index)
    (hp : ∀ j, ((2*k p:ℕ) + L.normExponent (J.decomposition.blockRange p)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j:ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)) :
    DVR.signedExponent (L.weightExponent (J.jordanScalarSum D k)
      D.uniformizer D.uniformizer_irreducible) = jordanWeightMinimum L D J k p := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  rw [J.jordanScalarSum_weightExponent D k p hp]
  unfold scalarWeightMinimum
  rw [signedExponent_min, signedExponent_finite_iInf, signedExponent_finite_iInf]
  apply congrArg₂ min
  · apply Finset.inf_congr rfl
    intro j hj
    rw [signedExponent_add]
    rfl
  · apply Finset.inf_congr rfl
    intro j hj
    rw [signedExponent_add, signedExponent_add, normGenerator_signed_value L D _ _
      (J.toFiniteModularAssembly.blockNormGenerator_spec D.uniformizer_irreducible j)]
    rfl

theorem jordan_weight_minimum_independent (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (k : J.index → ℕ) (p q : J.index)
    (hp : ∀ j, ((2*k p:ℕ) + L.normExponent (J.decomposition.blockRange p)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j:ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible))
    (hq : ∀ j, ((2*k q:ℕ) + L.normExponent (J.decomposition.blockRange q)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j:ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)) :
    jordanWeightMinimum L D J k p = jordanWeightMinimum L D J k q :=
  (jordan_weight_minimum L D J k p hp).symm.trans (jordan_weight_minimum L D J k q hq)

/-- Normalization of d(x), including its relative-error supremum. -/
theorem defect_source (D : DyadicBase A κ) (x : F) (hx : x ≠ 0) :
    (DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible x =
      DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
        (QuadraticDefect.ideal (A := A) x) +
      ((WithZero.log (DVR.multiplicativeValuation D.uniformizer D.uniformizer_irreducible x) : ℤ) : WithTop ℤ)) ∧
    (DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible x =
      ⨆ z : F, DVR.value D.uniformizer D.uniformizer_irreducible (x-z^2) +
        ((WithZero.log (DVR.multiplicativeValuation D.uniformizer D.uniformizer_irreducible x) : ℤ) : WithTop ℤ)) :=
  ⟨DVR.normalizedDefectValue_eq_difference D.uniformizer D.uniformizer_irreducible x hx,
    DVR.normalizedDefectValue_eq_errorSup D.uniformizer D.uniformizer_irreducible x hx⟩

/-- Linked whole-source export. The minimizing block is derived; both minima,
independence of that choice, normalized defect and square infinity, and the
general fractional signed indicator use the same form and carriers. -/
theorem betaSumNormGroups (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (k : J.index → ℕ) :
    (DVR.signedExponent (L.normExponent (J.jordanScalarSum D k)
      D.uniformizer D.uniformizer_irreducible) = jordanNormMinimum L D J k) ∧
    (∃ p : J.index,
      (∀ j, ((2*k p:ℕ) + L.normExponent (J.decomposition.blockRange p)
          D.uniformizer D.uniformizer_irreducible) ≤
        ((2*k j:ℕ) + L.normExponent (J.decomposition.blockRange j)
          D.uniformizer D.uniformizer_irreducible)) ∧
      DVR.signedExponent (L.weightExponent (J.jordanScalarSum D k)
        D.uniformizer D.uniformizer_irreducible) = jordanWeightMinimum L D J k p ∧
      ∀ q : J.index,
        (∀ j, ((2*k q:ℕ) + L.normExponent (J.decomposition.blockRange q)
            D.uniformizer D.uniformizer_irreducible) ≤
          ((2*k j:ℕ) + L.normExponent (J.decomposition.blockRange j)
            D.uniformizer D.uniformizer_irreducible)) →
        jordanWeightMinimum L D J k p = jordanWeightMinimum L D J k q) ∧
    (∀ x : F, x ≠ 0 →
      DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible x =
        ⨆ z : F, DVR.value D.uniformizer D.uniformizer_irreducible (x-z^2) +
          ((WithZero.log (DVR.multiplicativeValuation D.uniformizer D.uniformizer_irreducible x) : ℤ) : WithTop ℤ)) ∧
    (∀ y : F, DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible (y^2) = ⊤) ∧
    (∀ (S : Submodule A (Fin n → F)) (hS : S.FG) (r : ℤ),
      (∃ z ∈ normGroup L S,
        DVR.value D.uniformizer D.uniformizer_irreducible z = (r : WithTop ℤ)) ↔
        valueIndicator
          (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible (actualNorm L S hS))
          (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
            (actualWeight L S hS D.uniformizer)) r) := by
  refine ⟨jordan_norm_minimum L D J k, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p,hp⟩ := J.jordanScalarSum_exists_minimizer D k
    refine ⟨p,hp,jordan_weight_minimum L D J k p hp,?_⟩
    intro q hq
    exact jordan_weight_minimum_independent L D J k p q hp hq
  · intro x hx
    exact (defect_source D x hx).2
  · exact DVR.normalizedDefectValue_square D.uniformizer D.uniformizer_irreducible
  · exact fractional_valueIndicator L D


/-- The first minimum for an arbitrary chosen generator family. -/
def chosenNormMinimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) (b : J.index → A) : WithTop ℤ :=
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  Finset.univ.inf (fun j => (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
    DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j)))

/-- The second minimum retains the chosen xi_j/xi_p, without a canonical
choice of norm generators. Both finite infima use the same Jordan blocks. -/
def chosenWeightMinimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) (b : J.index → A) (p : J.index) : WithTop ℤ :=
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  min (Finset.univ.inf (fun j => (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
      DVR.signedExponent (L.weightExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)))
    (Finset.univ.inf (fun j => (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
      DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j)) +
      DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible
        (algebraMap A F (b j) / algebraMap A F (b p))))

/-- Nonzeroness is derived from the nondegenerate block, not assumed. -/
theorem chosen_generator_ne_zero (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (b : J.index → A)
    (hb : ∀ j, L.IsNormGenerator (J.decomposition.blockRange j) (b j)) (j : J.index) :
    b j ≠ 0 :=
  (hb j).ne_zero L _ (J.toFiniteModularAssembly.blockRange_normIdeal_ne_bot j)

private theorem chosen_scaledNorm_value (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (k : J.index → ℕ) (b : J.index → A)
    (hb : ∀ j, L.IsNormGenerator (J.decomposition.blockRange j) (b j)) (j : J.index) :
    DVR.signedExponent (((2*k j : ℕ) : ℕ∞) +
      L.normExponent (J.decomposition.blockRange j) D.uniformizer D.uniformizer_irreducible) =
      (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j)) := by
  rw [signedExponent_add, normGenerator_signed_value L D _ _ (hb j)]
  rfl

private theorem chosen_minimizer_iff (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (k : J.index → ℕ) (b : J.index → A)
    (hb : ∀ j, L.IsNormGenerator (J.decomposition.blockRange j) (b j)) (p : J.index) :
    (∀ j, (((2*k p : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b p)) ≤
      (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j))) ↔
    (∀ j, ((2*k p : ℕ) + L.normExponent (J.decomposition.blockRange p)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)) := by
  simp_rw [← chosen_scaledNorm_value L D J k b hb, DVR.signedExponent_le_iff]

/-- The norm minimum with every choice of norm generators. -/
theorem chosen_norm_minimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) (b : J.index → A)
    (hb : ∀ j, L.IsNormGenerator (J.decomposition.blockRange j) (b j)) :
    DVR.signedExponent (L.normExponent (J.jordanScalarSum D k)
      D.uniformizer D.uniformizer_irreducible) = chosenNormMinimum L D J k b := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  rw [J.jordanScalarSum_normExponent D k, signedExponent_finite_iInf]
  apply Finset.inf_congr rfl
  intro j hj
  exact chosen_scaledNorm_value L D J k b hb j

/-- The chosen-generator weight formula holds for every minimizing p, using
its b_j/b_p and the normalized defect, including infinity. -/
theorem chosen_weight_minimum (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer)
    (k : J.index → ℕ) (b : J.index → A)
    (hb : ∀ j, L.IsNormGenerator (J.decomposition.blockRange j) (b j)) (p : J.index)
    (hp : ∀ j, (((2*k p : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b p)) ≤
      (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j))) :
    DVR.signedExponent (L.weightExponent (J.jordanScalarSum D k)
      D.uniformizer D.uniformizer_irreducible) = chosenWeightMinimum L D J k b p := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  have hw : L.weightExponent (J.jordanScalarSum D k) D.uniformizer D.uniformizer_irreducible =
      L.scalarWeightMinimum D (fun j => J.decomposition.blockRange j) k b p :=
    L.scalarSum_weightExponent D _ J.decomposition.orthogonalFamily k b hb p
      (chosen_generator_ne_zero L D J b hb p) ((chosen_minimizer_iff L D J k b hb p).mp hp)
  rw [hw]
  unfold scalarWeightMinimum
  rw [signedExponent_min, signedExponent_finite_iInf, signedExponent_finite_iInf]
  apply congrArg₂ min
  · apply Finset.inf_congr rfl
    intro j hj
    rw [signedExponent_add]
    rfl
  · apply Finset.inf_congr rfl
    intro j hj
    rw [signedExponent_add, signedExponent_add, normGenerator_signed_value L D _ _ (hb j)]
    rfl

/-- Independence from every other minimizing q for the same arbitrary family. -/
theorem chosen_weight_minimum_independent (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (k : J.index → ℕ) (b : J.index → A)
    (hb : ∀ j, L.IsNormGenerator (J.decomposition.blockRange j) (b j)) (p q : J.index)
    (hp : ∀ j, (((2*k p : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b p)) ≤
      (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j)))
    (hq : ∀ j, (((2*k q : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b q)) ≤
      (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j))) :
    chosenWeightMinimum L D J k b p = chosenWeightMinimum L D J k b q :=
  (chosen_weight_minimum L D J k b hb p hp).symm.trans
    (chosen_weight_minimum L D J k b hb q hq)

/-- For any choice of the representatives ξⱼ, a minimizer p exists and every minimizer
satisfies the weight formula. The fractional signed indicator and normalized defect
are given by the same norm data. -/
theorem betaSumNormGroups_chosen (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (k : J.index → ℕ) (b : J.index → A)
    (hb : ∀ j, L.IsNormGenerator (J.decomposition.blockRange j) (b j)) :
    (∀ j, b j ≠ 0) ∧
    (DVR.signedExponent (L.normExponent (J.jordanScalarSum D k)
      D.uniformizer D.uniformizer_irreducible) = chosenNormMinimum L D J k b) ∧
    (∃ p : J.index, ∀ j, (((2*k p : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b p)) ≤
      (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
        DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j))) ∧
    (∀ p : J.index,
      (∀ j, (((2*k p : ℕ) : ℤ) : WithTop ℤ) +
          DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b p)) ≤
        (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
          DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j))) →
      DVR.signedExponent (L.weightExponent (J.jordanScalarSum D k)
        D.uniformizer D.uniformizer_irreducible) = chosenWeightMinimum L D J k b p ∧
      ∀ q : J.index,
        (∀ j, (((2*k q : ℕ) : ℤ) : WithTop ℤ) +
            DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b q)) ≤
          (((2*k j : ℕ) : ℤ) : WithTop ℤ) +
            DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (b j))) →
        chosenWeightMinimum L D J k b p = chosenWeightMinimum L D J k b q) ∧
    (∀ x : F, x ≠ 0 →
      DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible x =
        ⨆ z : F, DVR.value D.uniformizer D.uniformizer_irreducible (x-z^2) +
          ((WithZero.log (DVR.multiplicativeValuation D.uniformizer D.uniformizer_irreducible x) : ℤ) : WithTop ℤ)) ∧
    (∀ y : F, DVR.normalizedDefectValue D.uniformizer D.uniformizer_irreducible (y^2) = ⊤) ∧
    (∀ (S : Submodule A (Fin n → F)) (hS : S.FG) (r : ℤ),
      (∃ z ∈ normGroup L S,
        DVR.value D.uniformizer D.uniformizer_irreducible z = (r : WithTop ℤ)) ↔
        valueIndicator
          (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible (actualNorm L S hS))
          (DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
            (actualWeight L S hS D.uniformizer)) r) := by
  refine ⟨chosen_generator_ne_zero L D J b hb, chosen_norm_minimum L D J k b hb, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p,hp⟩ := J.jordanScalarSum_exists_minimizer D k
    exact ⟨p, (chosen_minimizer_iff L D J k b hb p).mpr hp⟩
  · intro p hp
    exact ⟨chosen_weight_minimum L D J k b hb p hp,
      fun q hq => chosen_weight_minimum_independent L D J k b hb p q hp hq⟩
  · intro x hx
    exact (defect_source D x hx).2
  · exact DVR.normalizedDefectValue_square D.uniformizer D.uniformizer_irreducible
  · exact fractional_valueIndicator L D

end BetaSum
end LocalDensityMass.BasedLattice
