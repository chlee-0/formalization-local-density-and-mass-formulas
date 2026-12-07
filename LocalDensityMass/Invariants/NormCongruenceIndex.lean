import LocalDensityMass.Geometry.Residual.ResidualLattice
import LocalDensityMass.Lattice.JordanRanks
import LocalDensityMass.Invariants.CanonicalInvariants
import Mathlib.RingTheory.Length
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Isomorphisms

/-! The intrinsic norm-congruence index and `lem:N-variation`.
The two kernel quotients give the variation without an explicit norm or
weight formula or identification of the norm image. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer

/-- The B_i, as a submodule of A_i. -/
def normLatticeIn (i : ℕ) : Submodule A (L.pairingLattice π i) :=
  (L.normLattice π i).comap (L.pairingLattice π i).subtype

theorem mem_normLatticeIn (i : ℕ) (x : L.pairingLattice π i) :
    x ∈ L.normLatticeIn D i ↔ 2 * π ^ i ∣ L.Q x := by
  change (x.val ∈ L.pairingLattice π i ∧ 2 * π ^ i ∣ L.Q x.val) ↔ _
  constructor
  · exact fun hx => hx.2
  · exact fun hx => ⟨x.property, hx⟩

abbrev NormCongruenceQuotient (i : ℕ) :=
  (L.pairingLattice π i) ⧸ L.normLatticeIn D i

/-- The author's definition λ_i, without substituting an explicit formula. -/
def normCongruenceIndex (i : ℕ) : ℕ∞ :=
  Module.length A (L.NormCongruenceQuotient D i)

private theorem norm_antitone {i j : ℕ} (hij : i ≤ j) :
    L.normLattice π j ≤ L.normLattice π i := by
  intro x hx
  exact ⟨L.pairingLattice_antitone π hij hx.1,
    (mul_dvd_mul_left 2 (pow_dvd_pow π hij)).trans hx.2⟩

private theorem norm_pi (i : ℕ) {x : Fin n → A} (hx : x ∈ L.normLattice π i) :
    π • x ∈ L.normLattice π (i+1) := by
  refine ⟨L.pairingLattice_pi_predecessor π (i+1) (by simpa using hx.1), ?_⟩
  rw [QuadraticMap.map_smul]
  change 2 * π ^ (i+1) ∣ (π * π) * L.Q x
  obtain ⟨a, ha⟩ := hx.2
  refine ⟨π * a, ?_⟩
  rw [ha, pow_succ]
  ring

private theorem congruencePower_mem (i : ℕ) (x : L.pairingLattice π i) :
    π ^ (D.ramificationIndex+i) • x ∈ L.normLatticeIn D i := by
  have hs : (2 * π ^ i) * (↑D.twoUnit⁻¹ : A) = π ^ (D.ramificationIndex+i) := by
    rw [D.two_eq, pow_add]
    calc
      ((D.twoUnit : A) * π ^ D.ramificationIndex * π ^ i) * ↑D.twoUnit⁻¹ =
          ((D.twoUnit : A) * ↑D.twoUnit⁻¹) * (π ^ D.ramificationIndex * π ^ i) := by ring
      _ = π ^ D.ramificationIndex * π ^ i := by simp
  have h := L.normLattice_smul_mem π i ((↑D.twoUnit⁻¹ : A) • x.val)
  rw [smul_smul, hs] at h
  exact h

theorem normCongruenceQuotient_finite (i : ℕ) : Finite (L.NormCongruenceQuotient D i) := by
  let r := D.ramificationIndex+i
  let R := CongruenceRing π r
  let ρ : A →+* R := Ideal.Quotient.mk (Ideal.span {π ^ r})
  have hρ : Function.Surjective ρ := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker ρ = Ideal.span {π ^ r} := Ideal.mk_ker
  letI : Finite R := D.quotient_finite r
  letI := ResidueScalars.module ρ hρ
    (ResidueScalars.quotient_kernel_annihilates ρ (π ^ r) hk
      (L.normLatticeIn D i) (L.congruencePower_mem D i))
  letI := ResidueScalars.finiteModule ρ hρ
    (ResidueScalars.quotient_kernel_annihilates ρ (π ^ r) hk
      (L.normLatticeIn D i) (L.congruencePower_mem D i))
  exact Module.finite_of_finite R

theorem normCongruenceIndex_ne_top (i : ℕ) : L.normCongruenceIndex D i ≠ ⊤ := by
  letI := L.normCongruenceQuotient_finite D i
  letI : IsArtinian A (L.NormCongruenceQuotient D i) :=
    isArtinian_of_finite (R := A) (M := L.NormCongruenceQuotient D i)
  exact Module.length_ne_top

-- The reduction is installed only within each private scalar-change
-- construction. No new algebra or scalar action is a caller premise.
private def residueLinear :
    letI := D.reduction.toAlgebra; A →ₗ[A] κ := by
  letI := D.reduction.toAlgebra
  exact { toFun := D.reduction
          map_add' := map_add D.reduction
          map_smul' := fun a b => by
            change D.reduction (a*b) = D.reduction a * D.reduction b
            exact map_mul D.reduction a b }

private theorem residue_length_one :
    letI := D.reduction.toAlgebra; Module.length A κ = 1 := by
  letI := D.reduction.toAlgebra
  rw [Module.length_eq_of_surjective (R := κ) (S := A) (M := κ)
    D.reduction_surjective, Module.length_eq_finrank, Module.finrank_self]
  simp

private def frobeniusLinear {M : Type*} [AddCommGroup M] [Module A M] :
    letI := D.reduction.toAlgebra
    (Q : QuadraticMap A M κ) → (∀ x y, Q (x+y) = Q x + Q y) → M →ₗ[A] κ := by
  letI := D.reduction.toAlgebra
  intro Q hadd
  refine { toFun := fun x => (frobeniusEquiv κ 2).symm (Q x)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    rw [hadd, map_add]
  · intro a x
    change (frobeniusEquiv κ 2).symm (Q (a • x)) =
      D.reduction a * (frobeniusEquiv κ 2).symm (Q x)
    have hq : Q (a • x) = (D.reduction a)^2 * Q x := by
      have h := Q.map_smul a x
      change Q (a • x) = D.reduction (a*a) * Q x at h
      simpa only [map_mul, pow_two] using h
    rw [hq, ← frobeniusEquiv_def κ 2 (D.reduction a),
      map_mul, RingEquiv.symm_apply_apply]

private theorem frobeniusLinear_eq_zero_iff {M : Type*} [AddCommGroup M] [Module A M] :
    letI := D.reduction.toAlgebra
    ∀ (Q : QuadraticMap A M κ) (hadd : ∀ x y, Q (x+y) = Q x + Q y) (x : M),
      frobeniusLinear D Q hadd x = 0 ↔ Q x = 0 := by
  letI := D.reduction.toAlgebra
  intro Q hadd x
  change (frobeniusEquiv κ 2).symm (Q x) = 0 ↔ Q x = 0
  constructor
  · intro hx
    apply (frobeniusEquiv κ 2).symm.injective
    simpa only [map_zero] using hx
  · intro hx
    rw [hx, map_zero]

private theorem image_length_le_one {M : Type*} [AddCommGroup M] [Module A M]
    (S T : Submodule A M) :
    letI := D.reduction.toAlgebra
    ∀ (r : T →ₗ[A] κ) (hr : ∀ x : T, r x = 0 ↔ x.val ∈ S),
      Module.length A (T.map S.mkQ) ≤ 1 := by
  letI := D.reduction.toAlgebra
  intro r hr
  let q := S.mkQ.comp T.subtype
  have hq : LinearMap.range q = T.map S.mkQ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y,hy⟩, rfl⟩
  have hk : LinearMap.ker q = LinearMap.ker r := by
    ext x
    change (Submodule.Quotient.mk x.val : M ⧸ S) = 0 ↔ r x = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact (hr x).symm
  let e := q.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq q.ker r.ker hk).trans r.quotKerEquivRange)
  rw [← hq, e.length_eq]
  calc
    Module.length A (LinearMap.range r) ≤ Module.length A κ :=
      Module.length_le_of_injective (LinearMap.range r).subtype (Submodule.subtype_injective _)
    _ = 1 := residue_length_one D

private theorem length_le_range_add_one {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
    (hf : Module.length A (LinearMap.ker f) ≤ 1) :
    Module.length A M ≤ Module.length A N + 1 := by
  let g := f.rangeRestrict
  have he := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) f.surjective_rangeRestrict
    (LinearMap.exact_subtype_ker_map g)
  rw [LinearMap.ker_rangeRestrict] at he
  calc
    Module.length A M = Module.length A (LinearMap.ker f) + Module.length A (LinearMap.range f) := he
    _ ≤ 1 + Module.length A N := add_le_add hf
      (Module.length_le_of_injective (LinearMap.range f).subtype (Submodule.subtype_injective _))
    _ = Module.length A N + 1 := add_comm _ _

private theorem reduction_zero_iff (a : A) : D.reduction a = 0 ↔ π ∣ a := by
  change a ∈ RingHom.ker D.reduction ↔ _
  rw [D.reduction_kernel, Ideal.mem_span_singleton]

private theorem two_ne_zero : (2 : A) ≠ 0 := by
  exact_mod_cast (by decide : (2 : ℕ) ≠ 0)

private theorem integral_reduction_zero_iff (i : ℕ) (x : L.normLattice π i) :
    D.reduction (L.integralQValue π i x) = 0 ↔ 2 * π ^ (i+1) ∣ L.Q x := by
  rw [reduction_zero_iff D]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← L.integralQValue_spec π i x, ha, pow_succ]
    ring
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀
      (mul_ne_zero (two_ne_zero (A := A)) (pow_ne_zero i D.uniformizer_irreducible.ne_zero))
    rw [L.integralQValue_spec, ha, pow_succ]
    ring

private theorem reduced_polar_zero (i : ℕ) (x y : L.normLattice π i)
    (hxy : π ^ (i+1) ∣ L.h x y) :
    D.reduction (QuadraticMap.polar (L.integralQValue π i) x y) = 0 := by
  obtain ⟨a, ha⟩ := hxy
  have hp : QuadraticMap.polar (L.integralQValue π i) x y = π * a := by
    apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
    rw [L.integralQValue_polar_spec, ha, pow_succ]
    ring
  rw [hp, map_mul, D.reduction_uniformizer, zero_mul]

private def pairingSuccInclusion (i : ℕ) :
    (L.pairingLattice π (i+1)) →ₗ[A] L.pairingLattice π i :=
  Submodule.inclusion (L.pairingLattice_antitone π (by omega))

private def succCarrier (i : ℕ) : Submodule A (L.pairingLattice π (i+1)) :=
  (L.normLattice π i).comap (L.pairingLattice π (i+1)).subtype

private theorem succCarrier_mem (i : ℕ) (x : L.pairingLattice π (i+1)) :
    x ∈ L.succCarrier D i ↔ 2 * π ^ i ∣ L.Q x := by
  constructor
  · exact fun hx => hx.2
  · intro hx
    exact ⟨L.pairingLattice_antitone π (by omega) x.property, hx⟩

/-- The literal image (A_(i+1) intersect B_i)/B_(i+1). -/
def normSuccKernel (i : ℕ) : Submodule A (L.NormCongruenceQuotient D (i+1)) :=
  (L.succCarrier D i).map (L.normLatticeIn D (i+1)).mkQ

private def succNormLift (i : ℕ) :
    (L.succCarrier D i) →ₗ[A] L.normLattice π i where
  toFun x := ⟨x.val.val, x.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def succReduced (i : ℕ) :
    letI := D.reduction.toAlgebra; QuadraticMap A (L.succCarrier D i) κ := by
  letI := D.reduction.toAlgebra
  exact (residueLinear D).compQuadraticMap
    ((L.integralQuadratic π i D.uniformizer_irreducible.ne_zero).comp (L.succNormLift D i))

private theorem succReduced_add (i : ℕ) :
    letI := D.reduction.toAlgebra
    ∀ x y : L.succCarrier D i,
      L.succReduced D i (x+y) = L.succReduced D i x + L.succReduced D i y := by
  letI := D.reduction.toAlgebra
  intro x y
  have hp : QuadraticMap.polar (L.succReduced D i) x y = 0 := by
    change D.reduction (L.integralQValue π i (L.succNormLift D i (x+y))) -
      D.reduction (L.integralQValue π i (L.succNormLift D i x)) -
      D.reduction (L.integralQValue π i (L.succNormLift D i y)) = 0
    rw [map_add, ← map_sub, ← map_sub]
    exact L.reduced_polar_zero D i (L.succNormLift D i x) (L.succNormLift D i y)
      (x.val.property y.val.val)
  change L.succReduced D i (x+y) - L.succReduced D i x - L.succReduced D i y = 0 at hp
  linear_combination hp

private theorem succReduced_zero_iff (i : ℕ) :
    letI := D.reduction.toAlgebra
    ∀ x : L.succCarrier D i,
      L.succReduced D i x = 0 ↔ x.val ∈ L.normLatticeIn D (i+1) := by
  letI := D.reduction.toAlgebra
  intro x
  change D.reduction (L.integralQValue π i (L.succNormLift D i x)) = 0 ↔ _
  rw [L.integral_reduction_zero_iff, L.mem_normLatticeIn]
  rfl

/-- The successor kernel has at most the length of the residue field. -/
theorem normSuccKernel_length_le_one (i : ℕ) : Module.length A (L.normSuccKernel D i) ≤ 1 := by
  letI := D.reduction.toAlgebra
  let r := frobeniusLinear D (M := L.succCarrier D i)
    (L.succReduced D i) (L.succReduced_add D i)
  apply image_length_le_one D (L.normLatticeIn D (i+1)) (L.succCarrier D i) r
  intro x
  exact (frobeniusLinear_eq_zero_iff D (L.succReduced D i) (L.succReduced_add D i) x).trans
    (L.succReduced_zero_iff D i x)

private def normSuccMap (i : ℕ) :
    L.NormCongruenceQuotient D (i+1) →ₗ[A] L.NormCongruenceQuotient D i :=
  (L.normLatticeIn D (i+1)).liftQ
    ((L.normLatticeIn D i).mkQ.comp (L.pairingSuccInclusion D i))
    (by
      intro x hx
      apply (Submodule.Quotient.mk_eq_zero (L.normLatticeIn D i)).mpr
      exact L.norm_antitone D (by omega) hx)

private theorem normSuccMap_ker (i : ℕ) :
    LinearMap.ker (L.normSuccMap D i) = L.normSuccKernel D i := by
  change LinearMap.ker ((L.normLatticeIn D (i+1)).liftQ
    ((L.normLatticeIn D i).mkQ.comp (L.pairingSuccInclusion D i)) _) = _
  erw [Submodule.ker_liftQ]
  change (LinearMap.ker ((L.normLatticeIn D i).mkQ.comp (L.pairingSuccInclusion D i))).map
    (L.normLatticeIn D (i+1)).mkQ =
      (L.succCarrier D i).map (L.normLatticeIn D (i+1)).mkQ
  congr 1
  ext x
  change (Submodule.Quotient.mk (L.pairingSuccInclusion D i x) :
    L.NormCongruenceQuotient D i) = 0 ↔ x.val ∈ L.normLattice π i
  rw [Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

theorem normCongruenceIndex_succ_le (i : ℕ) :
    L.normCongruenceIndex D (i+1) ≤ L.normCongruenceIndex D i + 1 := by
  apply length_le_range_add_one (L.normSuccMap D i)
  rw [L.normSuccMap_ker]
  exact L.normSuccKernel_length_le_one D i

private def pairingPi (i : ℕ) :
    (L.pairingLattice π i) →ₗ[A] L.pairingLattice π (i+1) where
  toFun x := ⟨π • x.val,
    L.pairingLattice_pi_predecessor π (i+1) (by simpa using x.property)⟩
  map_add' x y := Subtype.ext (smul_add π x.val y.val)
  map_smul' a x := Subtype.ext (smul_comm π a x.val)

private def predCarrier (i : ℕ) : Submodule A (L.pairingLattice π i) :=
  (L.normLatticeIn D (i+1)).comap (L.pairingPi D i)

private theorem predCarrier_mem (i : ℕ) (x : L.pairingLattice π i) :
    x ∈ L.predCarrier D i ↔ 2 * π ^ i ∣ π * L.Q x := by
  change L.pairingPi D i x ∈ L.normLatticeIn D (i+1) ↔ _
  rw [L.mem_normLatticeIn]
  change 2 * π ^ (i+1) ∣ L.Q (π • x.val) ↔ _
  rw [QuadraticMap.map_smul]
  change 2 * π ^ (i+1) ∣ (π * π) * L.Q x.val ↔ _
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀ D.uniformizer_irreducible.ne_zero
    calc
      π * (π * L.Q x.val) = (π * π) * L.Q x.val := by ring
      _ = (2 * π ^ (i+1)) * a := ha
      _ = π * ((2 * π ^ i) * a) := by rw [pow_succ]; ring
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    calc
      (π * π) * L.Q x.val = π * (π * L.Q x.val) := by ring
      _ = π * ((2 * π ^ i) * a) := by rw [ha]
      _ = (2 * π ^ (i+1)) * a := by rw [pow_succ]; ring

/-- The literal quotient image of {x in A_i | 2π^i divides πQ(x)}. -/
def normPredKernel (i : ℕ) : Submodule A (L.NormCongruenceQuotient D i) :=
  (L.predCarrier D i).map (L.normLatticeIn D i).mkQ

private def predNormLift (i : ℕ) :
    (L.predCarrier D i) →ₗ[A] L.normLattice π (i+1) where
  toFun x := ⟨π • x.val.val, x.property⟩
  map_add' x y := Subtype.ext (smul_add π x.val.val y.val.val)
  map_smul' a x := Subtype.ext (smul_comm π a x.val.val)

private theorem predValue_spec (i : ℕ) (x : L.predCarrier D i) :
    (2 * π ^ i) * L.integralQValue π (i+1) (L.predNormLift D i x) =
      π * L.Q x.val.val := by
  apply mul_left_cancel₀ D.uniformizer_irreducible.ne_zero
  calc
    π * ((2 * π ^ i) * L.integralQValue π (i+1) (L.predNormLift D i x)) =
        (2 * π ^ (i+1)) * L.integralQValue π (i+1) (L.predNormLift D i x) := by
      rw [pow_succ]
      ring
    _ = L.Q (π • x.val.val) := L.integralQValue_spec π (i+1) (L.predNormLift D i x)
    _ = π * (π * L.Q x.val.val) := by
      rw [QuadraticMap.map_smul]
      change (π * π) * L.Q x.val.val = _
      ring

private def predReduced (i : ℕ) :
    letI := D.reduction.toAlgebra; QuadraticMap A (L.predCarrier D i) κ := by
  letI := D.reduction.toAlgebra
  exact (residueLinear D).compQuadraticMap
    ((L.integralQuadratic π (i+1) D.uniformizer_irreducible.ne_zero).comp (L.predNormLift D i))

private theorem predReduced_add (i : ℕ) :
    letI := D.reduction.toAlgebra
    ∀ x y : L.predCarrier D i,
      L.predReduced D i (x+y) = L.predReduced D i x + L.predReduced D i y := by
  letI := D.reduction.toAlgebra
  intro x y
  have hp : QuadraticMap.polar (L.predReduced D i) x y = 0 := by
    change D.reduction (L.integralQValue π (i+1) (L.predNormLift D i (x+y))) -
      D.reduction (L.integralQValue π (i+1) (L.predNormLift D i x)) -
      D.reduction (L.integralQValue π (i+1) (L.predNormLift D i y)) = 0
    rw [map_add, ← map_sub, ← map_sub]
    apply L.reduced_polar_zero D (i+1) (L.predNormLift D i x) (L.predNormLift D i y)
    obtain ⟨a, ha⟩ := x.val.property y.val.val
    refine ⟨a, ?_⟩
    change L.h (π • x.val.val) (π • y.val.val) = π ^ ((i+1)+1) * a
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [ha]
    simp only [pow_add, pow_one, pow_two]
    ring
  change L.predReduced D i (x+y) - L.predReduced D i x - L.predReduced D i y = 0 at hp
  linear_combination hp

private theorem predReduced_zero_iff (i : ℕ) :
    letI := D.reduction.toAlgebra
    ∀ x : L.predCarrier D i,
      L.predReduced D i x = 0 ↔ x.val ∈ L.normLatticeIn D i := by
  letI := D.reduction.toAlgebra
  intro x
  change D.reduction (L.integralQValue π (i+1) (L.predNormLift D i x)) = 0 ↔ _
  rw [reduction_zero_iff D, L.mem_normLatticeIn]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀ D.uniformizer_irreducible.ne_zero
    calc
      π * L.Q x.val.val = (2 * π ^ i) *
          L.integralQValue π (i+1) (L.predNormLift D i x) := (L.predValue_spec D i x).symm
      _ = π * ((2 * π ^ i) * a) := by rw [ha]; ring
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀
      (mul_ne_zero (two_ne_zero (A := A)) (pow_ne_zero i D.uniformizer_irreducible.ne_zero))
    rw [L.predValue_spec, ha]
    ring

/-- The multiplication kernel also injects into the residue field. -/
theorem normPredKernel_length_le_one (i : ℕ) : Module.length A (L.normPredKernel D i) ≤ 1 := by
  letI := D.reduction.toAlgebra
  let r := frobeniusLinear D (M := L.predCarrier D i)
    (L.predReduced D i) (L.predReduced_add D i)
  apply image_length_le_one D (L.normLatticeIn D i) (L.predCarrier D i) r
  intro x
  exact (frobeniusLinear_eq_zero_iff D (L.predReduced D i) (L.predReduced_add D i) x).trans
    (L.predReduced_zero_iff D i x)

private def normPredMap (i : ℕ) :
    L.NormCongruenceQuotient D i →ₗ[A] L.NormCongruenceQuotient D (i+1) :=
  (L.normLatticeIn D i).liftQ
    ((L.normLatticeIn D (i+1)).mkQ.comp (L.pairingPi D i))
    (by
      intro x hx
      apply (Submodule.Quotient.mk_eq_zero (L.normLatticeIn D (i+1))).mpr
      exact L.norm_pi D i hx)

private theorem normPredMap_ker (i : ℕ) :
    LinearMap.ker (L.normPredMap D i) = L.normPredKernel D i := by
  change LinearMap.ker ((L.normLatticeIn D i).liftQ
    ((L.normLatticeIn D (i+1)).mkQ.comp (L.pairingPi D i)) _) = _
  erw [Submodule.ker_liftQ]
  change (LinearMap.ker ((L.normLatticeIn D (i+1)).mkQ.comp (L.pairingPi D i))).map
    (L.normLatticeIn D i).mkQ =
      (L.predCarrier D i).map (L.normLatticeIn D i).mkQ
  congr 1
  ext x
  change (Submodule.Quotient.mk (L.pairingPi D i x) :
    L.NormCongruenceQuotient D (i+1)) = 0 ↔
      L.pairingPi D i x ∈ L.normLatticeIn D (i+1)
  exact Submodule.Quotient.mk_eq_zero _

theorem normCongruenceIndex_le_succ_add_one (i : ℕ) :
    L.normCongruenceIndex D i ≤ L.normCongruenceIndex D (i+1) + 1 := by
  apply length_le_range_add_one (L.normPredMap D i)
  rw [L.normPredMap_ker]
  exact L.normPredKernel_length_le_one D i

/-- The two intrinsic length inequalities of lem:N-variation. -/
theorem normCongruenceIndex_variation (i : ℕ) :
    L.normCongruenceIndex D (i+1) ≤ L.normCongruenceIndex D i + 1 ∧
      L.normCongruenceIndex D i ≤ L.normCongruenceIndex D (i+1) + 1 :=
  ⟨L.normCongruenceIndex_succ_le D i, L.normCongruenceIndex_le_succ_add_one D i⟩

/-- The congruence index in integer absolute-value form, using finiteness of the two lattice lengths. -/
theorem normCongruenceIndex_toNat_variation (i : ℕ) :
    |((L.normCongruenceIndex D (i+1)).toNat : ℤ) -
      ((L.normCongruenceIndex D i).toNat : ℤ)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := L.normCongruenceIndex_variation D i
  have hi := L.normCongruenceIndex_ne_top D i
  have hs := L.normCongruenceIndex_ne_top D (i+1)
  rw [← ENat.natCast_toNat hi, ← ENat.natCast_toNat hs] at h1 h2
  have hn1 : (L.normCongruenceIndex D (i+1)).toNat ≤
      (L.normCongruenceIndex D i).toNat + 1 := by exact_mod_cast h1
  have hn2 : (L.normCongruenceIndex D i).toNat ≤
      (L.normCongruenceIndex D (i+1)).toNat + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> omega

end LocalDensityMass.BasedLattice
