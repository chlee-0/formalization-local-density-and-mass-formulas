import LocalDensityMass.Foundations.CotangentTheory.AdaptedSaturatedComparison

/-! Identity-compatible localization at the adapted ambient minor.
The raw point is constructed from the derived divisions of counit values.
The localized comparison retains its entire torsion kernel; regularity and
smoothness are separate obligations. -/
noncomputable section
namespace LocalDensityMass.AdaptedMinorLocalization
universe u
variable (A : Type u) [CommRing A] [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R : Type u) [CommRing R] [Algebra A R] (π : A)
variable {ι : Type} (g : ι → R) (ε : R →ₐ[A] A)
variable (hdiv : ∀ i, ∃ z : A, ε (g i) = π * z)
local notation "P" => AffineDilatation.Presentation A R π g
local notation "S" => AffineDilatation.Ring A F R π g
local instance minorRawRing : CommRing P := Ideal.Quotient.commRing _
local instance minorSaturatedRing : CommRing S := Ideal.Quotient.commRing _
local instance minorSaturatedSMul : SMul S S := ⟨(· * ·)⟩
local instance minorSaturatedDistrib : DistribMulAction S S :=
  (Semiring.toModule : Module S S).toDistribMulAction
local instance minorSaturatedModule : Module S S := Semiring.toModule

omit [IsDomain A] in
/-- Counit divisions construct a point of the raw equations. -/
def rawCounit : P →ₐ[A] A :=
  AffineDilatation.presentationLift A R π g ε (fun i => (hdiv i).choose)
    (fun i => by simpa using (hdiv i).choose_spec.symm)

omit [IsDomain A] in
@[simp] theorem rawCounit_coefficient (x : R) :
    rawCounit A R π g ε hdiv (AffineDilatation.baseMap A R π g x) = ε x :=
  by
  have he := AffineDilatation.presentationLift_baseMap A R π g ε (fun i => (hdiv i).choose)
    (fun i => by simpa using (hdiv i).choose_spec.symm)
  exact congrArg (fun f : R →ₐ[A] A => f x) he

omit [IsDomain A] in
@[simp] theorem rawCounit_generator (i : ι) :
    rawCounit A R π g ε hdiv (AffineDilatation.generator A R π g i) = (hdiv i).choose :=
  AffineDilatation.presentationLift_generator A R π g ε _ _ i

/-- The real raw point descends through the scalar-torsion quotient. -/
def saturatedCounit : S →ₐ[A] A :=
  FlatClosure.lift A F P (rawCounit A R π g ε hdiv)

@[simp] theorem saturatedCounit_saturation (x : P) :
    saturatedCounit A F R π g ε hdiv (AffineDilatation.saturation A F R π g x) =
      rawCounit A R π g ε hdiv x :=
  AlgHom.congr_fun (FlatClosure.lift_quotientMap A F P (rawCounit A R π g ε hdiv)) x

@[simp] theorem saturatedCounit_coefficient (x : R) :
    saturatedCounit A F R π g ε hdiv (AffineDilatation.comparison A F R π g x) = ε x := by
  change saturatedCounit A F R π g ε hdiv
    (AffineDilatation.saturation A F R π g (AffineDilatation.baseMap A R π g x)) = _
  rw [saturatedCounit_saturation, rawCounit_coefficient]

variable (Δ : R)
abbrev RawOpen := Localization.Away (AffineDilatation.baseMap A R π g Δ)
abbrev SaturatedOpen := Localization.Away
  (AffineDilatation.saturation A F R π g (AffineDilatation.baseMap A R π g Δ))

/-- The saturation map localized at the same coefficient of Δ. -/
def comparison : RawOpen A R π g Δ →ₐ[A] SaturatedOpen A F R π g Δ :=
  IsLocalization.Away.mapₐ _ _ (AffineDilatation.saturation A F R π g)
    (AffineDilatation.baseMap A R π g Δ)

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem comparison_coefficient (x : P) :
    comparison A F R π g Δ (algebraMap P (RawOpen A R π g Δ) x) =
      algebraMap S (SaturatedOpen A F R π g Δ) (AffineDilatation.saturation A F R π g x) :=
  by
  change IsLocalization.Away.map _ _ (AffineDilatation.saturation A F R π g).toRingHom _
    (algebraMap P (RawOpen A R π g Δ) x) = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

omit [IsDomain A] [IsFractionRing A F] in
theorem comparison_surjective : Function.Surjective (comparison A F R π g Δ) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective
    (AffineDilatation.baseMap A R π g Δ) (FlatClosure.quotientMap_surjective A F P)

omit [IsDomain A] [IsFractionRing A F] in
/-- The entire localized raw kernel is the transported scalar-torsion ideal. -/
theorem comparison_kernel : RingHom.ker (comparison A F R π g Δ).toRingHom =
    (FlatClosure.ideal A F P).map (algebraMap P (RawOpen A R π g Δ)) := by
  have hs : RingHom.ker (AffineDilatation.saturation A F R π g).toRingHom =
      FlatClosure.ideal A F P := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  calc
    _ = (RingHom.ker (AffineDilatation.saturation A F R π g).toRingHom).map
        (algebraMap P (RawOpen A R π g Δ)) :=
      LocalizedCenterRelations.kernel_eq_map
        (AffineDilatation.saturation A F R π g).toRingHom
        (AffineDilatation.baseMap A R π g Δ) (RawOpen A R π g Δ) (SaturatedOpen A F R π g Δ)
        (comparison A F R π g Δ).toRingHom (comparison_coefficient A F R π g Δ)
    _ = _ := congrArg (Ideal.map (algebraMap P (RawOpen A R π g Δ))) hs

/-- Localization removes exactly the scalar torsion of the raw open. -/
theorem comparison_kernel_scalarTorsion :
    RingHom.ker (comparison A F R π g Δ).toRingHom =
      FlatClosure.ideal A F (RawOpen A R π g Δ) := by
  letI : Module.IsTorsionFree A (SaturatedOpen A F R π g Δ) :=
    DilatationLocalization.away_torsionFree A S
      (AffineDilatation.saturation A F R π g (AffineDilatation.baseMap A R π g Δ)) _
  apply le_antisymm
  · rw [comparison_kernel]
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨a, ha, hax⟩ := (FlatClosure.mem_ideal_iff A F P x).mp hx
    apply (FlatClosure.mem_ideal_iff A F (RawOpen A R π g Δ) _).mpr
    refine ⟨a, ha, ?_⟩
    change a • (Algebra.algHom A P (RawOpen A R π g Δ)) x = 0
    rw [← map_smul, hax, map_zero]
  · exact FlatClosure.ideal_le_ker A F _ (comparison A F R π g Δ)

/-- On a DVR the complete minor-open raw kernel is literally π-power torsion. -/
theorem comparison_mem_kernel [IsDiscreteValuationRing A] (hπ : Irreducible π)
    (x : RawOpen A R π g Δ) :
    x ∈ RingHom.ker (comparison A F R π g Δ).toRingHom ↔ ∃ n : ℕ, π ^ n • x = 0 := by
  rw [comparison_kernel_scalarTorsion, FlatClosure.mem_ideal_iff]
  constructor
  · rintro ⟨a, ha, hax⟩
    obtain ⟨n, z, hz⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [hz, mul_smul] at hax
    refine ⟨n, ?_⟩
    have h := congrArg ((↑z⁻¹ : A) • ·) hax
    simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul, smul_zero] using h
  · rintro ⟨n, hn⟩
    exact ⟨π ^ n, pow_ne_zero n hπ.ne_zero, hn⟩

local instance minorOpenLocalization :
    IsLocalization.Away (AffineDilatation.comparison A F R π g Δ) (SaturatedOpen A F R π g Δ) :=
  inferInstanceAs (IsLocalization.Away
    (AffineDilatation.saturation A F R π g (AffineDilatation.baseMap A R π g Δ))
    (SaturatedOpen A F R π g Δ))

variable (hΔ : IsUnit (ε Δ))
/-- Only the proved unit counit value is used to extend the raw identity point. -/
def rawOpenCounit : RawOpen A R π g Δ →ₐ[A] A :=
  DilatationLocalization.awayPoint A P (AffineDilatation.baseMap A R π g Δ) _ (rawCounit A R π g ε hdiv)
    (by simpa using hΔ)

def saturatedOpenCounit : SaturatedOpen A F R π g Δ →ₐ[A] A :=
  DilatationLocalization.awayPoint A S (AffineDilatation.comparison A F R π g Δ) _ (saturatedCounit A F R π g ε hdiv)
    (by simpa using hΔ)

omit [IsDomain A] in
@[simp] theorem rawOpenCounit_coefficient (x : P) :
    rawOpenCounit A R π g ε hdiv Δ hΔ (algebraMap P (RawOpen A R π g Δ) x) =
      rawCounit A R π g ε hdiv x :=
  DilatationLocalization.awayPoint_apply A P _ _ _ _ x

@[simp] theorem saturatedOpenCounit_coefficient (x : S) :
    saturatedOpenCounit A F R π g ε hdiv Δ hΔ
      (algebraMap S (SaturatedOpen A F R π g Δ) x) = saturatedCounit A F R π g ε hdiv x :=
  DilatationLocalization.awayPoint_apply A S _ _ _ _ x

/-- Compatibility holds on the entire raw minor open. -/
theorem openCounit_comparison :
    (saturatedOpenCounit A F R π g ε hdiv Δ hΔ).comp (comparison A F R π g Δ) =
      rawOpenCounit A R π g ε hdiv Δ hΔ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (AffineDilatation.baseMap A R π g Δ))
  ext x
  change saturatedOpenCounit A F R π g ε hdiv Δ hΔ
    (comparison A F R π g Δ (algebraMap P (RawOpen A R π g Δ) x)) =
      rawOpenCounit A R π g ε hdiv Δ hΔ (algebraMap P (RawOpen A R π g Δ) x)
  rw [comparison_coefficient, saturatedOpenCounit_coefficient,
    rawOpenCounit_coefficient, saturatedCounit_saturation]

omit [IsDomain A] in
/-- The constructed raw minor point retains its augmented cotangent. -/
def rawCotangentEquiv :
    AffineEtaleReduction.IdentityDifferential.Module (RawOpen A R π g Δ)
      (rawOpenCounit A R π g ε hdiv Δ hΔ) ≃ₗ[A]
    AffineEtaleReduction.IdentityDifferential.Module P (rawCounit A R π g ε hdiv) := by
  letI : Algebra.FormallyEtale P (RawOpen A R π g Δ) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (AffineDilatation.baseMap A R π g Δ))
  exact AffineEtaleReduction.IdentityDifferential.etaleCotangentEquiv P
    (rawCounit A R π g ε hdiv) (rawOpenCounit A R π g ε hdiv Δ hΔ)
    (by ext x; exact rawOpenCounit_coefficient A R π g ε hdiv Δ hΔ x)

omit [IsDomain A] in
@[simp] theorem rawCotangentEquiv_d (x : P) :
    rawCotangentEquiv A R π g ε hdiv Δ hΔ
      (AffineEtaleReduction.IdentityDifferential.d (RawOpen A R π g Δ)
        (rawOpenCounit A R π g ε hdiv Δ hΔ) (algebraMap P (RawOpen A R π g Δ) x)) =
      AffineEtaleReduction.IdentityDifferential.d P (rawCounit A R π g ε hdiv) x := by
  letI : Algebra.FormallyEtale P (RawOpen A R π g Δ) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (AffineDilatation.baseMap A R π g Δ))
  exact AffineEtaleReduction.IdentityDifferential.etaleCotangentEquiv_d P _ _ _ x

/-- The same saturated point separately retains its augmented cotangent. -/
def saturatedCotangentEquiv :
    AffineEtaleReduction.IdentityDifferential.Module (SaturatedOpen A F R π g Δ)
      (saturatedOpenCounit A F R π g ε hdiv Δ hΔ) ≃ₗ[A]
    AffineEtaleReduction.IdentityDifferential.Module S (saturatedCounit A F R π g ε hdiv) := by
  letI : Algebra.FormallyEtale S (SaturatedOpen A F R π g Δ) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers
      (AffineDilatation.saturation A F R π g (AffineDilatation.baseMap A R π g Δ)))
  exact AffineEtaleReduction.IdentityDifferential.etaleCotangentEquiv S
    (saturatedCounit A F R π g ε hdiv) (saturatedOpenCounit A F R π g ε hdiv Δ hΔ)
    (by ext x; exact saturatedOpenCounit_coefficient A F R π g ε hdiv Δ hΔ x)

@[simp] theorem saturatedCotangentEquiv_d (x : S) :
    saturatedCotangentEquiv A F R π g ε hdiv Δ hΔ
      (AffineEtaleReduction.IdentityDifferential.d (SaturatedOpen A F R π g Δ)
        (saturatedOpenCounit A F R π g ε hdiv Δ hΔ) (algebraMap S (SaturatedOpen A F R π g Δ) x)) =
      AffineEtaleReduction.IdentityDifferential.d S (saturatedCounit A F R π g ε hdiv) x := by
  letI : Algebra.FormallyEtale S (SaturatedOpen A F R π g Δ) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers
      (AffineDilatation.saturation A F R π g (AffineDilatation.baseMap A R π g Δ)))
  exact AffineEtaleReduction.IdentityDifferential.etaleCotangentEquiv_d S _ _ _ x

omit [IsDomain A] in
/-- The minor is now a unit in the raw open, not merely at the identity. -/
theorem raw_minor_isUnit : IsUnit (algebraMap P (RawOpen A R π g Δ)
    (AffineDilatation.baseMap A R π g Δ)) := IsLocalization.Away.algebraMap_isUnit _

omit [IsDomain A] [IsFractionRing A F] in
theorem saturated_minor_isUnit : IsUnit (algebraMap S (SaturatedOpen A F R π g Δ)
    (AffineDilatation.comparison A F R π g Δ)) := IsLocalization.Away.algebraMap_isUnit _

omit [IsDomain A] in
/-- The coefficient matrix becomes invertible after this localization.
This says nothing about bare polynomial partial derivatives. -/
theorem raw_matrix_isUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hm : M.det = Δ) :
    IsUnit (M.map (((Algebra.algHom A P (RawOpen A R π g Δ)).comp
      (AffineDilatation.baseMap A R π g)).toRingHom)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  change IsUnit ((((Algebra.algHom A P (RawOpen A R π g Δ)).comp
    (AffineDilatation.baseMap A R π g)).toRingHom.mapMatrix M).det)
  rw [← RingHom.map_det, hm]
  exact raw_minor_isUnit A R π g Δ

/-- Named concrete conclusion: points, complete kernel, and minor units. -/
def MinorConclusion : Prop :=
  (∀ x : R, rawOpenCounit A R π g ε hdiv Δ hΔ
      (algebraMap P (RawOpen A R π g Δ) (AffineDilatation.baseMap A R π g x)) = ε x) ∧
  (saturatedOpenCounit A F R π g ε hdiv Δ hΔ).comp (comparison A F R π g Δ) =
    rawOpenCounit A R π g ε hdiv Δ hΔ ∧
  Function.Surjective (comparison A F R π g Δ) ∧
  RingHom.ker (comparison A F R π g Δ).toRingHom =
    FlatClosure.ideal A F (RawOpen A R π g Δ) ∧
  IsUnit (algebraMap P (RawOpen A R π g Δ) (AffineDilatation.baseMap A R π g Δ)) ∧
  IsUnit (algebraMap S (SaturatedOpen A F R π g Δ) (AffineDilatation.comparison A F R π g Δ)) ∧
  (∀ x : P, rawCotangentEquiv A R π g ε hdiv Δ hΔ
    (AffineEtaleReduction.IdentityDifferential.d (RawOpen A R π g Δ)
      (rawOpenCounit A R π g ε hdiv Δ hΔ) (algebraMap P (RawOpen A R π g Δ) x)) =
    AffineEtaleReduction.IdentityDifferential.d P (rawCounit A R π g ε hdiv) x) ∧
  (∀ x : S, saturatedCotangentEquiv A F R π g ε hdiv Δ hΔ
    (AffineEtaleReduction.IdentityDifferential.d (SaturatedOpen A F R π g Δ)
      (saturatedOpenCounit A F R π g ε hdiv Δ hΔ) (algebraMap S (SaturatedOpen A F R π g Δ) x)) =
    AffineEtaleReduction.IdentityDifferential.d S (saturatedCounit A F R π g ε hdiv) x)

/-- The point and kernel conclusion is constructed, without a supplied certificate. -/
theorem minorConclusion : MinorConclusion A F R π g ε hdiv Δ hΔ :=
  ⟨fun x => (rawOpenCounit_coefficient A R π g ε hdiv Δ hΔ _).trans
    (rawCounit_coefficient A R π g ε hdiv x),
    openCounit_comparison A F R π g ε hdiv Δ hΔ,
    comparison_surjective A F R π g Δ, comparison_kernel_scalarTorsion A F R π g Δ,
    raw_minor_isUnit A R π g Δ, saturated_minor_isUnit A F R π g Δ,
    rawCotangentEquiv_d A R π g ε hdiv Δ hΔ,
    saturatedCotangentEquiv_d A F R π g ε hdiv Δ hΔ⟩

end LocalDensityMass.AdaptedMinorLocalization

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def minorCenterClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def minorCenterClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def minorCenterClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def minorCenterClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance minorCenterClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def minorCenterQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def minorCenterAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def minorCenterCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def minorCenterCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def minorCenterCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def minorCenterCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def minorCenterCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def minorCenterCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def minorCenterCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra

variable [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

local instance minorFullDividedCommRing (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    CommRing (FullDividedFinal G a c k F π hπ u v) :=
  inferInstanceAs (CommRing (Localization.Away (dividedFinalDenominator G a c k F π hπ u v)))

local instance minorFullDividedAlgebra (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    Algebra A (FullDividedFinal G a c k F π hπ u v) :=
  inferInstanceAs (Algebra A (Localization.Away (dividedFinalDenominator G a c k F π hπ u v)))

/-- Same full-generator divided ambient after the adapted minor shrinking. -/
def fullMinorEquiv (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (Δ : Localization.Away v) :
    AdaptedMinorLocalization.SaturatedOpen A F _ π (selectedFinalEquations G a c k u v j) Δ ≃ₐ[A]
      Localization.Away (selectedFinalEquiv G a c k F π hπ u v j he
        (AffineDilatation.comparison A F _ π (selectedFinalEquations G a c k u v j) Δ)) :=
  SaturatedCenterComparison.awayEquiv A (selectedFinalEquiv G a c k F π hπ u v j he) _

/-- All final coefficients survive the extra minor localization in the full chart. -/
theorem fullMinorEquiv_coefficient (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (Δ x : Localization.Away v) :
    fullMinorEquiv G a c k F π hπ u v j he Δ
      (algebraMap _ _ (AffineDilatation.comparison A F _ π (selectedFinalEquations G a c k u v j) x)) =
      algebraMap (FullDividedFinal G a c k F π hπ u v) _
        (fullFinalEquiv G a c k F π hπ u v
          (AffineDilatation.comparison A F _ π (fullFinalEquations G a c k u v) x)) := by
  exact (SaturatedCenterComparison.awayEquiv_coefficient A
    (selectedFinalEquiv G a c k F π hπ u v j he) _ _).trans
    (congrArg (algebraMap (FullDividedFinal G a c k F π hπ u v) _)
      (selectedFinalEquiv_coefficient G a c k F π hπ u v j he x))

/-- Raw-minor comparison to the same full divided ambient minor open. -/
def fullMinorRawComparison (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (Δ : Localization.Away v) :=
  (fullMinorEquiv G a c k F π hπ u v j he Δ).toAlgHom.comp
    (AdaptedMinorLocalization.comparison A F _ π (selectedFinalEquations G a c k u v j) Δ)

theorem fullMinorRawComparison_surjective (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (Δ : Localization.Away v) :
    Function.Surjective (fullMinorRawComparison G a c k F π hπ u v j he Δ) :=
  (fullMinorEquiv G a c k F π hπ u v j he Δ).surjective.comp
    (AdaptedMinorLocalization.comparison_surjective A F _ π _ Δ)

/-- The kernel of `fullMinorRawComparison`, as one constant: its instance arguments are checked once
here, not again in every statement that mentions this kernel. -/
def fullMinorRawKernel (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (Δ : Localization.Away v) :=
  RingHom.ker (fullMinorRawComparison G a c k F π hπ u v j he Δ).toRingHom

/-- Equivalence to the real full chart retains the entire localized raw kernel. -/
theorem fullMinorRawComparison_kernel (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (Δ : Localization.Away v) :
    fullMinorRawKernel G a c k F π hπ u v j he Δ =
      FlatClosure.ideal A F
        (AdaptedMinorLocalization.RawOpen A _ π (selectedFinalEquations G a c k u v j) Δ) := by
  unfold fullMinorRawKernel
  calc
    _ = RingHom.ker (AdaptedMinorLocalization.comparison A F _ π
        (selectedFinalEquations G a c k u v j) Δ).toRingHom := by
      ext x
      change fullMinorEquiv G a c k F π hπ u v j he Δ
        (AdaptedMinorLocalization.comparison A F _ π (selectedFinalEquations G a c k u v j) Δ x) = 0 ↔ _
      exact map_eq_zero_iff _ (fullMinorEquiv G a c k F π hπ u v j he Δ).injective
    _ = _ := AdaptedMinorLocalization.comparison_kernel_scalarTorsion A F _ π _ Δ

/-- Literal chain-rule coordinate matrix in the real raw minor open. -/
def rawSelectedMinorMatrix (π : A)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    Matrix (Fin d) (Fin d)
      (AdaptedMinorLocalization.RawOpen A _ π (selectedFinalEquations G a c k u v j)
        (finalJacobianMinor G a c k u v j t)) :=
  (selectedPolynomialMatrix G a c k u v j t).map
    (((Algebra.algHom A _ _).comp
      (AffineDilatation.baseMap A _ π (selectedFinalEquations G a c k u v j))).toRingHom)

omit [IsDomain A] in
/-- Invertibility is derived for ambient-coordinate derivatives via the
proved polynomial chain rule, not by replacing them with bare pderivs. -/
theorem rawSelectedMinorMatrix_isUnit (π : A)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    IsUnit (rawSelectedMinorMatrix G a c k π u v j t) :=
  AdaptedMinorLocalization.raw_matrix_isUnit A _ π _ _ _
    (selectedPolynomialMatrix_det G a c k u v j t)

variable [Fintype k] [Algebra.FiniteType A B]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Identity-compatible minor opens of the raw and same saturated chart.
All prior full center, polynomial, and differential data are retained. -/
def AdaptedMinorNeighborhood (hk : Function.Surjective (algebraMap A k))
    (π : A) (hπ : π ≠ 0) : Prop :=
  AdaptedSaturatedNeighborhood G a c k F hε hk π hπ ∧
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ _hv : localCoordinates G a c k u v = 1,
    ∃ hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
    ∃ hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
        (selectedFinalEquations G a c k u v j i) = π * z,
    ∃ t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
    ∃ hΔ : IsUnit (adaptedCounit G a c hε u hu v hvunit (finalJacobianMinor G a c k u v j t)),
    ∃ he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j),
    AdaptedMinorLocalization.MinorConclusion A F _ π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv (finalJacobianMinor G a c k u v j t) hΔ ∧
    Function.Surjective (fullMinorRawComparison G a c k F π hπ u v j he
      (finalJacobianMinor G a c k u v j t)) ∧
    fullMinorRawKernel G a c k F π hπ u v j he (finalJacobianMinor G a c k u v j t) =
      FlatClosure.ideal A F (AdaptedMinorLocalization.RawOpen A _ π
        (selectedFinalEquations G a c k u v j) (finalJacobianMinor G a c k u v j t)) ∧
    IsUnit (rawSelectedMinorMatrix G a c k π u v j t) ∧
    (∀ x : Localization.Away v, fullMinorEquiv G a c k F π hπ u v j he
        (finalJacobianMinor G a c k u v j t)
        (algebraMap _ _ (AffineDilatation.comparison A F _ π (selectedFinalEquations G a c k u v j) x)) =
      algebraMap (FullDividedFinal G a c k F π hπ u v) _
        (fullFinalEquiv G a c k F π hπ u v
          (AffineDilatation.comparison A F _ π (fullFinalEquations G a c k u v) x)))

omit [Algebra.FiniteType A B] in
/-- Divisions, minor, and full-center equality are derived from the same
polynomial neighborhood, rather than supplied as new certificates. -/
theorem adaptedMinorNeighborhood_of_polynomial
    (hk : Function.Surjective (algebraMap A k)) (π : A) (hπ : π ≠ 0)
    (h : AdaptedPolynomialNeighborhood G a c k hε hk π) :
    AdaptedMinorNeighborhood G a c k F hε hk π hπ := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl,
    hi, hcounit, hpoint, hcot, hbasis, hdiv, p, hp, hscalar, hs, q, hq, t, ht,
    hminor, hcoeff, hambasis⟩ := h.1
  let he := finalCenterIdeal_eq G a c k π u v j (hv.symm ▸ isUnit_one) heq
  exact ⟨adaptedSaturatedNeighborhood_of_polynomial G a c k F hε hk π hπ h,
    u, hu, d, j, v, hv, hvunit, hdiv, t, hminor, he,
    AdaptedMinorLocalization.minorConclusion A F _ π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv (finalJacobianMinor G a c k u v j t) hminor,
    fullMinorRawComparison_surjective G a c k F π hπ u v j he _,
    fullMinorRawComparison_kernel G a c k F π hπ u v j he _,
    rawSelectedMinorMatrix_isUnit G a c k π u v j t,
    fullMinorEquiv_coefficient G a c k F π hπ u v j he _⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage constructs raw and saturated minor opens with
compatible counits and complete localized scalar-torsion kernel, retaining the
same full-generator divided chart and all prior polynomial and center data. -/
theorem geometricDilatationStage_adaptedMinorNeighborhood
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        Center.AdaptedMinorNeighborhood G a c κ F hε D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedPolynomialPresentation D m
  exact ⟨r, a, c, hε, Center.adaptedMinorNeighborhood_of_polynomial G a c κ F hε
    D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero h⟩

end LocalDensityMass.BasedLattice
