import LocalDensityMass.Geometry.Smoothening.DilatationLocalization

/-! Exact saturated kernels of the divided comparison. Saturation is
retained: the divided old equations are not asserted to generate an already
saturated ideal. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineDilatation
variable (A : Type*) [CommRing A] [IsDomain A]
variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]
variable (π : A) {σ : Type*} (g : σ → R) (q : R →ₐ[A] B)
local instance ambientCommRing : CommRing (Ring A F R π g) := Ideal.Quotient.commRing _
local instance ambientSMul : SMul (Ring A F R π g) (Ring A F R π g) := ⟨(· * ·)⟩
local instance ambientDistrib : DistribMulAction (Ring A F R π g) (Ring A F R π g) :=
  (Semiring.toModule : Module (Ring A F R π g) (Ring A F R π g)).toDistribMulAction
local instance ambientModule : Module (Ring A F R π g) (Ring A F R π g) := Semiring.toModule
local instance originalCommRing : CommRing (Ring A F B π (q ∘ g)) := Ideal.Quotient.commRing _
local instance originalSMul : SMul (Ring A F B π (q ∘ g)) (Ring A F B π (q ∘ g)) := ⟨(· * ·)⟩
local instance originalDistrib : DistribMulAction (Ring A F B π (q ∘ g)) (Ring A F B π (q ∘ g)) :=
  (Semiring.toModule : Module (Ring A F B π (q ∘ g)) (Ring A F B π (q ∘ g))).toDistribMulAction
local instance originalModule : Module (Ring A F B π (q ∘ g)) (Ring A F B π (q ∘ g)) := Semiring.toModule

/-- The map of saturated dilatations at the same indexed generators. -/
def map : Ring A F R π g →ₐ[A] Ring A F B π (q ∘ g) :=
  lift A F R π g ((comparison A F B π (q ∘ g)).comp q) (by
    intro i
    exact ⟨coordinate A F B π (q ∘ g) i,
      (coordinate_relation A F B π (q ∘ g) i).symm⟩)

@[simp] theorem map_comparison :
    (map A F R B π g q).comp (comparison A F R π g) =
      (comparison A F B π (q ∘ g)).comp q :=
  lift_comparison A F R π g _ _

/-- The old kernel ideal extended to the saturated ambient dilatation. -/
def coefficientKernel : Ideal (Ring A F R π g) :=
  (RingHom.ker q.toRingHom).map (comparison A F R π g).toRingHom

/-- Surjectivity and the complete new kernel follow from the literal universal
properties. The scalar saturation cannot be dropped from this statement. -/
theorem map_kernel_and_surjective (hπ : π ≠ 0) (hq : Function.Surjective q) :
    Function.Surjective (map A F R B π g q) ∧
    (∀ z : Ring A F R π g, map A F R B π g q z = 0 ↔
      ∃ a : A, a ≠ 0 ∧ a • z ∈ coefficientKernel A F R B π g q) := by
  let S := Ring A F R π g
  let T := Ring A F B π (q ∘ g)
  let I := coefficientKernel A F R B π g q
  let Q := S ⧸ I
  letI : CommRing Q := Ideal.Quotient.commRing _
  letI : Module A Q := Algebra.toModule
  let H := FlatClosure.Ring A F Q
  let p : S →ₐ[A] Q := Ideal.Quotient.mkₐ A I
  let v : S →ₐ[A] H := (FlatClosure.quotientMap A F Q).comp p
  let f := map A F R B π g q
  have hI : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change f (comparison A F R π g x) = 0
    rw [← AlgHom.comp_apply, map_comparison]
    change comparison A F B π (q ∘ g) (q x) = 0
    rw [show q x = 0 from hx, map_zero]
  let w : Q →ₐ[A] T := Ideal.Quotient.liftₐ I f hI
  let u : H →ₐ[A] T := FlatClosure.lift A F Q w
  have huv : u.comp v = f := by
    rw [show v = (FlatClosure.quotientMap A F Q).comp p from rfl,
      ← AlgHom.comp_assoc, FlatClosure.lift_quotientMap]
    exact Ideal.Quotient.liftₐ_comp I f hI
  have hvker : RingHom.ker q.toRingHom ≤
      RingHom.ker (v.comp (comparison A F R π g)).toRingHom := by
    intro x hx
    change v (comparison A F R π g x) = 0
    have hp : p (comparison A F R π g x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    change FlatClosure.quotientMap A F Q (p _) = 0
    rw [hp, map_zero]
  let b : B →ₐ[A] H := AlgHom.liftOfSurjective q hq
    (v.comp (comparison A F R π g)) hvker
  have hb : b.comp q = v.comp (comparison A F R π g) :=
    AlgHom.liftOfSurjective_comp q hq _ hvker
  have hc : CenterCondition A B π (q ∘ g) b := by
    intro i
    refine ⟨v (coordinate A F R π g i), ?_⟩
    rw [← v.commutes, ← map_mul, coordinate_relation]
    exact AlgHom.congr_fun hb (g i)
  let t : T →ₐ[A] H := lift A F B π (q ∘ g) b hc
  have htv : t.comp f = v := by
    apply hom_ext A F R π g hπ
    rw [AlgHom.comp_assoc, show f = map A F R B π g q from rfl,
      map_comparison, ← AlgHom.comp_assoc, lift_comparison]
    exact hb
  have hut : u.comp t = AlgHom.id A T := by
    apply hom_ext A F B π (q ∘ g) hπ
    rw [AlgHom.comp_assoc, lift_comparison]
    apply (AlgHom.cancel_right hq).mp
    rw [AlgHom.comp_assoc, hb, ← AlgHom.comp_assoc, huv, map_comparison]
    rfl
  have htu : t.comp u = AlgHom.id A H := by
    have hv : Function.Surjective v :=
      (FlatClosure.quotientMap_surjective A F Q).comp (Ideal.Quotient.mkₐ_surjective A I)
    apply (AlgHom.cancel_right hv).mp
    rw [AlgHom.comp_assoc, huv, htv]
    rfl
  have huinj : Function.Injective u := by
    intro x y hxy
    have ht := congrArg t hxy
    simpa only [← AlgHom.comp_apply, htu, AlgHom.id_apply] using ht
  have hvs : Function.Surjective v :=
    (FlatClosure.quotientMap_surjective A F Q).comp (Ideal.Quotient.mkₐ_surjective A I)
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := hvs (t y)
    refine ⟨z, ?_⟩
    rw [← AlgHom.congr_fun huv z]
    change u (v z) = y
    rw [hz, ← AlgHom.comp_apply, hut]
    rfl
  · intro z
    have hf : f z = 0 ↔ v z = 0 := by
      rw [← AlgHom.congr_fun huv z, ← map_zero u]
      change u (v z) = u 0 ↔ v z = 0
      exact huinj.eq_iff
    rw [hf]
    change FlatClosure.quotientMap A F Q (p z) = 0 ↔ _
    change Ideal.Quotient.mk (FlatClosure.ideal A F Q) (p z) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, FlatClosure.mem_ideal_iff]
    constructor
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change p (a • z) = 0
      rw [Algebra.smul_def, map_mul, p.commutes]
      simpa only [Algebra.smul_def] using haz
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      rw [Algebra.smul_def]
      rw [← p.commutes, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [Algebra.smul_def] using haz)

/-- Over the DVR the exact saturation is by powers of the uniformizer. -/
theorem map_kernel_iff_power [IsDiscreteValuationRing A] (hπ : Irreducible π)
    (hq : Function.Surjective q) (z : Ring A F R π g) :
    map A F R B π g q z = 0 ↔
      ∃ n : ℕ, π ^ n • z ∈ coefficientKernel A F R B π g q := by
  rw [(map_kernel_and_surjective A F R B π g q hπ.ne_zero hq).2 z]
  constructor
  · rintro ⟨a, ha, haz⟩
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [hu, mul_smul] at haz
    exact ⟨n, by simpa only [← Algebra.smul_def, smul_smul, ← mul_assoc, Units.inv_mul, one_mul] using
      ((coefficientKernel A F R B π g q).mul_mem_left
        (algebraMap A (Ring A F R π g) (↑u⁻¹ : A)) haz)⟩
  · rintro ⟨n, hn⟩
    exact ⟨π ^ n, pow_ne_zero n hπ.ne_zero, hn⟩

/-- ALL literal pi-squared quotients of old equations, before taking their ideal. -/
def dividedKernelIdeal : Ideal (Ring A F R π g) := Ideal.span
  {y | ∃ x : R, q x = 0 ∧ comparison A F R π g x =
    algebraMap A (Ring A F R π g) π ^ 2 * y}

/-- All divided equations belong to the new kernel; cancellation occurs
only in its saturated target ring. -/
theorem dividedKernelIdeal_le_kernel (hπ : π ≠ 0) :
    dividedKernelIdeal A F R B π g q ≤ RingHom.ker (map A F R B π g q).toRingHom := by
  apply Ideal.span_le.mpr
  rintro y ⟨x, hx, he⟩
  have hz : map A F R B π g q (comparison A F R π g x) = 0 := by
    rw [← AlgHom.comp_apply, map_comparison]
    change comparison A F B π (q ∘ g) (q x) = 0
    rw [hx, map_zero]
  rw [he, map_mul, map_pow, AlgHom.commutes] at hz
  rw [← map_pow, ← Algebra.smul_def] at hz
  exact (smul_eq_zero_iff_right (pow_ne_zero 2 hπ)).mp hz

/-- The complete kernel is the scalar saturation of the divided equations.
Divisibility is the only additional premise. No kernel presentation is supplied. -/
theorem map_kernel_iff_divided (hπ : π ≠ 0) (hq : Function.Surjective q)
    (hd : ∀ x : R, q x = 0 → ∃ y : Ring A F R π g,
      comparison A F R π g x = algebraMap A (Ring A F R π g) π ^ 2 * y)
    (z : Ring A F R π g) : map A F R B π g q z = 0 ↔
      ∃ a : A, a ≠ 0 ∧ a • z ∈ dividedKernelIdeal A F R B π g q := by
  have hi : coefficientKernel A F R B π g q ≤ dividedKernelIdeal A F R B π g q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨y, he⟩ := hd x hx
    change comparison A F R π g x ∈ dividedKernelIdeal A F R B π g q
    rw [he]
    exact (dividedKernelIdeal A F R B π g q).mul_mem_left _
      (Ideal.subset_span ⟨x, hx, he⟩)
  constructor
  · intro hz
    obtain ⟨a, ha, haz⟩ := (map_kernel_and_surjective A F R B π g q hπ hq).2 z |>.mp hz
    exact ⟨a, ha, hi haz⟩
  · rintro ⟨a, ha, haz⟩
    have h := dividedKernelIdeal_le_kernel A F R B π g q hπ haz
    change map A F R B π g q (a • z) = 0 at h
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← Algebra.smul_def] at h
    exact (smul_eq_zero_iff_right ha).mp h

/-- Uniformizer-power saturation gives the same exact divided kernel on a DVR. -/
theorem map_kernel_iff_divided_power [IsDiscreteValuationRing A] (hπ : Irreducible π)
    (hq : Function.Surjective q)
    (hd : ∀ x : R, q x = 0 → ∃ y : Ring A F R π g,
      comparison A F R π g x = algebraMap A (Ring A F R π g) π ^ 2 * y)
    (z : Ring A F R π g) : map A F R B π g q z = 0 ↔
      ∃ n : ℕ, π ^ n • z ∈ dividedKernelIdeal A F R B π g q := by
  rw [map_kernel_iff_divided A F R B π g q hπ.ne_zero hq hd z]
  constructor
  · rintro ⟨a, ha, haz⟩
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [hu, mul_smul] at haz
    exact ⟨n, by simpa only [← Algebra.smul_def, smul_smul, ← mul_assoc,
      Units.inv_mul, one_mul] using
      ((dividedKernelIdeal A F R B π g q).mul_mem_left
        (algebraMap A (Ring A F R π g) (↑u⁻¹ : A)) haz)⟩
  · rintro ⟨n, hn⟩
    exact ⟨π ^ n, pow_ne_zero n hπ.ne_zero, hn⟩

end LocalDensityMass.AffineDilatation

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A] [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def kernelQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def kernelAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def kernelClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def kernelClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def kernelClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def kernelClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance kernelClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] (π : A)

/-- The generic map is exactly the comparison. -/
theorem map_eq_dividedComparison :
    AffineDilatation.map A F (Ambient G a c) (Initial G a c) π
      (centerGenerators G a c k) (comparison G a c) = dividedComparison G a c k F π := rfl

/-- Surjectivity of the real divided comparison does not require density or completeness. -/
theorem dividedComparison_surjective (hπ : π ≠ 0) :
    Function.Surjective (dividedComparison G a c k F π) := by
  rw [← map_eq_dividedComparison]
  exact (AffineDilatation.map_kernel_and_surjective A F (Ambient G a c) (Initial G a c) π
    (centerGenerators G a c k) (comparison G a c) hπ (comparison_surjective G a c)).1

/-- The ideal of all pi-squared divided old kernel equations. -/
def dividedEquationsIdeal : Ideal (DividedAmbient G a c k F π) :=
  AffineDilatation.dividedKernelIdeal A F (Ambient G a c) (Initial G a c) π
    (centerGenerators G a c k) (comparison G a c)

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Algebra.FiniteType A B] [Fintype k]
variable (hπ : Irreducible π)
  (hk : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hks : Function.Surjective (algebraMap A k))
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

include hπ hk hks hr in
/-- Exact full divided kernel, including every equation introduced by saturation. -/
theorem dividedComparison_kernel_iff (z : DividedAmbient G a c k F π) :
    dividedComparison G a c k F π z = 0 ↔
      ∃ n : ℕ, π ^ n • z ∈ dividedEquationsIdeal G a c k F π := by
  rw [← map_eq_dividedComparison]
  apply AffineDilatation.map_kernel_iff_divided_power A F (Ambient G a c) (Initial G a c) π
    (centerGenerators G a c k) (comparison G a c) hπ (comparison_surjective G a c)
  intro x hx
  obtain ⟨y, ⟨he, _⟩, _⟩ := kernel_divided_equation G a c k F π hπ hk hks hr x hx
  exact ⟨y, he⟩

include hπ hk hks hr in
/-- The same exact saturated kernel is retained in the successor open. -/
theorem dividedSuccessorComparison_kernel_iff (z : DividedAmbient G a c k F π) :
    dividedSuccessorComparison G a c k F π hπ.ne_zero z = 0 ↔
      ∃ n : ℕ, π ^ n • z ∈ dividedEquationsIdeal G a c k F π := by
  rw [dividedSuccessorComparison_kernel]
  exact dividedComparison_kernel_iff G a c k F π hπ hk hks hr z

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Fintype k] in
include hπ in
/-- The comparison onto the same recursive successor open is surjective. -/
theorem dividedSuccessorComparison_surjective :
    Function.Surjective (dividedSuccessorComparison G a c k F π hπ.ne_zero) :=
  (dividedEquiv G a c k F π hπ.ne_zero).surjective.comp
    (dividedComparison_surjective G a c k F π hπ.ne_zero)

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage derives surjectivity and the complete saturated divided
kernel, both in the divided chart and in the same recursive successor open. -/
theorem geometricDilatationStage_dividedKernel
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))) ∧
      Function.Surjective (Center.dividedComparison G a c κ F D.uniformizer) ∧
      Function.Surjective (Center.dividedSuccessorComparison G a c κ F D.uniformizer
        D.uniformizer_irreducible.ne_zero) ∧
      (∀ z : Center.DividedAmbient G a c κ F D.uniformizer,
        (Center.dividedComparison G a c κ F D.uniformizer z = 0 ↔
          ∃ t : ℕ, D.uniformizer ^ t • z ∈ Center.dividedEquationsIdeal G a c κ F D.uniformizer) ∧
        (Center.dividedSuccessorComparison G a c κ F D.uniformizer
          D.uniformizer_irreducible.ne_zero z = 0 ↔
          ∃ t : ℕ, D.uniformizer ^ t • z ∈ Center.dividedEquationsIdeal G a c κ F D.uniformizer)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hu, hr⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hk : RingHom.ker (algebraMap A κ) = IsLocalRing.maximalIdeal A :=
    D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm
  exact ⟨r, a, c, hu,
    Center.dividedComparison_surjective G a c κ F D.uniformizer D.uniformizer_irreducible.ne_zero,
    Center.dividedSuccessorComparison_surjective G a c κ F D.uniformizer D.uniformizer_irreducible,
    fun z => ⟨Center.dividedComparison_kernel_iff G a c κ F D.uniformizer
      D.uniformizer_irreducible hk D.reduction_surjective hr z,
      Center.dividedSuccessorComparison_kernel_iff G a c κ F D.uniformizer
        D.uniformizer_irreducible hk D.reduction_surjective hr z⟩⟩

end LocalDensityMass.BasedLattice
