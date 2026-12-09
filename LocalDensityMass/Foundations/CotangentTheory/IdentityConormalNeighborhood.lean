import LocalDensityMass.Foundations.CotangentTheory.LocalConormalCoordinates
import LocalDensityMass.Geometry.Smoothening.IdentityJacobianCotangent

/-! Identity-compatible neighborhoods for selected conormal coordinates.
The additional localization retains the same integral augmentation. No full
adapted ideal or divided-ambient smoothness is asserted. -/
noncomputable section
open scoped TensorProduct CategoryTheory.MonObj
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
@[reducible] def identityNeighborhoodClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def identityNeighborhoodClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def identityNeighborhoodClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def identityNeighborhoodClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance identityNeighborhoodClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def identityNeighborhoodQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def identityNeighborhoodAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def identityNeighborhoodCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def identityNeighborhoodCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def identityNeighborhoodCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def identityNeighborhoodCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule


variable [Fintype k]

omit [IsNoetherianRing A] in
/-- The contracted-center identity is the reduction of the same counit. -/
theorem centerCounit_coordinates (x : B) :
    Descended.counit (A := A) B k (AlgebraicClosure k)
      (coordinates B (Descended.universalPoint (A := A) B k (AlgebraicClosure k)) x) =
      algebraMap A k (counit (A := A) B x) := by
  have h := congrArg (coordinates B)
    (Descended.pointOfCoordinates_counit (A := A) B k (AlgebraicClosure k))
  change coordinates B (CategoryTheory.CategoryStruct.comp
    (affineMap ((Descended.counit (A := A) B k (AlgebraicClosure k)).restrictScalars A))
    (Descended.universalPoint (A := A) B k (AlgebraicClosure k))) =
    coordinates B (1 : affine (A := A) k ⟶ affine (A := A) B) at h
  rw [coordinates_comp, coordinates_one] at h
  exact AlgHom.congr_fun h x

/-- The old minor has its literal residue counit value. -/
theorem centerCounit_minor :
    Descended.counit (A := A) B k (AlgebraicClosure k) (minor G a c k (AlgebraicClosure k)) =
      algebraMap A k (counit (A := A) B (quotientMap G a (minorImage G a c))) :=
  centerCounit_coordinates k _

variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- The identity extends to the same old-minor open center. -/
def identityPoint : Localized G a c k (AlgebraicClosure k) →ₐ[k] k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (minor G a c k (AlgebraicClosure k)))
    (f := Descended.counit (A := A) B k (AlgebraicClosure k)) (by
      rintro ⟨_, j, rfl⟩
      rw [map_pow, centerCounit_minor]
      exact (hε.map (algebraMap A k)).pow j)

theorem identityPoint_apply (x : DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :
    identityPoint G a c k hε
      (algebraMap _ (Localized G a c k (AlgebraicClosure k)) x) =
      Descended.counit (A := A) B k (AlgebraicClosure k) x :=
  IsLocalization.lift_eq _ _

/-- The prime used for local conormal selection is the kernel of the identity. -/
def identityPrime : Ideal (Localized G a c k (AlgebraicClosure k)) :=
  RingHom.ker (identityPoint G a c k hε).toRingHom

instance identityPrime_isPrime : (identityPrime G a c k hε).IsPrime :=
  RingHom.ker_isPrime _

/-- The ambient augmentation is the same counit on the chart. -/
def chartCounit : Ambient G a c →ₐ[A] A :=
  (localizedAugmentation G a c (counit (A := A) B) hε).comp (comparison G a c)

/-- On every ambient coordinate, residue identity and integral counit agree. -/
theorem identityPoint_ambientCoordinates :
    ((identityPoint G a c k hε).restrictScalars A).comp
      (ambientCoordinates G a c k (AlgebraicClosure k)) =
      (Algebra.ofId A k).comp (chartCounit G a c hε) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (minorImage G a c))
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro f
  change identityPoint G a c k hε
    (ambientCoordinates G a c k (AlgebraicClosure k)
      (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f))) = _
  have hp : ambientCoordinates G a c k (AlgebraicClosure k)
      (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f)) =
      point G a c k (AlgebraicClosure k) (MvPolynomial.aeval G.val f) := by
    letI : Algebra B (Localized G a c k (AlgebraicClosure k)) :=
      (point G a c k (AlgebraicClosure k)).toAlgebra
    letI : SMul B (Localized G a c k (AlgebraicClosure k)) := Algebra.toSMul
    letI : SMul A (Localized G a c k (AlgebraicClosure k)) := Algebra.toSMul
    letI : IsScalarTower A B (Localized G a c k (AlgebraicClosure k)) :=
      IsScalarTower.of_algHom (point G a c k (AlgebraicClosure k))
    exact ambientPoint_polynomial G a c _ _ f
  rw [hp, point_apply, identityPoint_apply, centerCounit_coordinates]
  exact congrArg (algebraMap A k) (ambientAugmentation_apply G a c (counit (A := A) B) hε f).symm

/-- Selecting the neighborhood at the identity reflects its unit value
through a residue-unit reflection premise, later derived from the DVR. -/
theorem chartCounit_isUnit_of_not_mem
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x)
    (u : Ambient G a c)
    (hu : ambientCoordinates G a c k (AlgebraicClosure k) u ∉ identityPrime G a c k hε) :
    IsUnit (chartCounit G a c hε u) := by
  apply hreflect
  have he := AlgHom.congr_fun (identityPoint_ambientCoordinates G a c k hε) u
  change identityPoint G a c k hε (ambientCoordinates G a c k (AlgebraicClosure k) u) ≠ 0 at hu
  exact he ▸ hu

/-- Extend the same integral augmentation to the additional principal open. -/
def neighborhoodCounit (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u)) :
    CoordinateAmbient G a c u →ₐ[A] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers u) (f := chartCounit G a c hε) (by
    rintro ⟨_, j, rfl⟩
    simpa only [map_pow] using hu.pow j)

theorem neighborhoodCounit_apply (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (x : Ambient G a c) :
    neighborhoodCounit G a c hε u hu (algebraMap _ (CoordinateAmbient G a c u) x) =
      chartCounit G a c hε x := IsLocalization.lift_eq _ _

/-- The further neighborhood retains every polynomial counit coordinate. -/
theorem neighborhoodCounit_polynomial (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (f : G.Ring) :
    neighborhoodCounit G a c hε u hu (algebraMap _ (CoordinateAmbient G a c u)
      (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f))) =
      counit (A := A) B (MvPolynomial.aeval G.val f) := by
  rw [neighborhoodCounit_apply]
  exact ambientAugmentation_apply G a c (counit (A := A) B) hε f

/-- Formal étaleness of this literal localization preserves the augmented cotangent module. -/
def neighborhoodCotangentEquiv (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u)) :
    IdentityDifferential.Module (CoordinateAmbient G a c u) (neighborhoodCounit G a c hε u hu) ≃ₗ[A]
      IdentityDifferential.Module (Ambient G a c) (chartCounit G a c hε) := by
  letI : Algebra.FormallyEtale (Ambient G a c) (CoordinateAmbient G a c u) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers u)
  exact IdentityDifferential.etaleCotangentEquiv (Ambient G a c) (chartCounit G a c hε)
    (neighborhoodCounit G a c hε u hu) (by apply AlgHom.ext; intro x; exact neighborhoodCounit_apply G a c hε u hu x)

theorem neighborhoodCotangentEquiv_d (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (x : Ambient G a c) :
    neighborhoodCotangentEquiv G a c hε u hu
      (IdentityDifferential.d (CoordinateAmbient G a c u) (neighborhoodCounit G a c hε u hu)
        (algebraMap _ (CoordinateAmbient G a c u) x)) =
      IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x :=
  IdentityDifferential.etaleCotangentEquiv_d _ _ _ _ x

/-- Localize the same chart at the comparison image of u. -/
abbrev Neighborhood (u : Ambient G a c) := Localization.Away (comparison G a c u)

/-- The further comparison preserves the same integral coordinate maps. -/
def neighborhoodComparison (u : Ambient G a c) :
    CoordinateAmbient G a c u →ₐ[A] Neighborhood G a c u :=
  IsLocalization.Away.mapₐ _ _ (comparison G a c) u

omit [CategoryTheory.GrpObj (affine (A := A) B)] in
theorem neighborhoodComparison_apply (u x : Ambient G a c) :
    neighborhoodComparison G a c u (algebraMap _ (CoordinateAmbient G a c u) x) =
      algebraMap (Initial G a c) (Neighborhood G a c u) (comparison G a c x) := by
  change IsLocalization.Away.map _ _ (comparison G a c).toRingHom u _ = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

omit [CategoryTheory.GrpObj (affine (A := A) B)] in
theorem neighborhoodComparison_surjective (u : Ambient G a c) :
    Function.Surjective (neighborhoodComparison G a c u) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective u (comparison_surjective G a c)

/-- The same derived unit also extends the chart counit. -/
def initialNeighborhoodCounit (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u)) :
    Neighborhood G a c u →ₐ[A] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (comparison G a c u))
    (f := localizedAugmentation G a c (counit (A := A) B) hε) (by
      rintro ⟨_, j, rfl⟩
      rw [map_pow]
      exact hu.pow j)

theorem initialNeighborhoodCounit_apply (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (x : Initial G a c) :
    initialNeighborhoodCounit G a c hε u hu
      (algebraMap _ (Neighborhood G a c u) x) =
      localizedAugmentation G a c (counit (A := A) B) hε x :=
  IsLocalization.lift_eq _ _

/-- The real further comparison preserves both integral augmentations. -/
theorem neighborhoodComparison_counit (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) :
    (initialNeighborhoodCounit G a c hε u hu).comp (neighborhoodComparison G a c u) =
      neighborhoodCounit G a c hε u hu := by
  apply IsLocalization.algHom_ext (Submonoid.powers u)
  apply AlgHom.ext
  intro x
  change initialNeighborhoodCounit G a c hε u hu
    (neighborhoodComparison G a c u (algebraMap _ (CoordinateAmbient G a c u) x)) =
      neighborhoodCounit G a c hε u hu (algebraMap _ (CoordinateAmbient G a c u) x)
  rw [neighborhoodComparison_apply, initialNeighborhoodCounit_apply, neighborhoodCounit_apply]
  rfl

/-- The further localization retains the same group identity module. -/
def initialNeighborhoodCotangentEquiv (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) :
    IdentityDifferential.Module (Neighborhood G a c u) (initialNeighborhoodCounit G a c hε u hu) ≃ₗ[A]
      IdentityDifferential.Module B (counit (A := A) B) := by
  letI : Algebra.FormallyEtale (Initial G a c) (Neighborhood G a c u) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (comparison G a c u))
  exact (IdentityDifferential.etaleCotangentEquiv (Initial G a c)
    (localizedAugmentation G a c (counit (A := A) B) hε)
    (initialNeighborhoodCounit G a c hε u hu)
    (by apply AlgHom.ext; intro x; exact initialNeighborhoodCounit_apply G a c hε u hu x)).trans
      (originalCotangentEquiv G a c (counit (A := A) B) hε)

theorem initialNeighborhoodCotangentEquiv_d (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (x : B) :
    initialNeighborhoodCotangentEquiv G a c hε u hu
      (IdentityDifferential.d (Neighborhood G a c u) (initialNeighborhoodCounit G a c hε u hu)
        (algebraMap _ (Neighborhood G a c u) (algebraMap B (Initial G a c) x))) =
      IdentityDifferential.d B (counit (A := A) B) x := by
  simp only [initialNeighborhoodCotangentEquiv, LinearEquiv.trans_apply]
  rw [IdentityDifferential.etaleCotangentEquiv_d, originalCotangentEquiv_d]

variable [Algebra.FiniteType A B]

/-- The selected integral conormal basis can be chosen in a neighborhood
whose integral augmentation value is a unit. -/
theorem exists_identityConormal_basis (hk : Function.Surjective (algebraMap A k))
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    ∃ u : Ambient G a c, ambientCoordinates G a c k (AlgebraicClosure k) u ∉ identityPrime G a c k hε ∧
      IsUnit (chartCounit G a c hε u) ∧
      ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
      ∃ b : Module.Basis (Fin d) (CoordinateCenter G a c k u)
        (LocalizedModule (Submonoid.powers (ambientCoordinates G a c k (AlgebraicClosure k) u))
          (residueCenterExtension G a c k hk).Cotangent),
        ∀ i, centerGenerators G a c k (j i) ∈ integralIdeal G a c k (AlgebraicClosure k) ∧
          b i = LocalizedModule.mkLinearMap
            (Submonoid.powers (ambientCoordinates G a c k (AlgebraicClosure k) u))
            (residueCenterExtension G a c k hk).Cotangent (residueConormalGenerators G a c k hk (j i)) := by
  obtain ⟨u, hu, d, j, b, hb⟩ := localConormal_basis G a c k hk (identityPrime G a c k hε)
  exact ⟨u, hu, chartCounit_isUnit_of_not_mem G a c k hε hreflect u hu, d, j, b, hb⟩

/-- Concrete identity-neighborhood data: maps, augmentations, cotangent
identifications and selected integral conormal coordinates. All are derived. -/
def IdentityNeighborhood (hk : Function.Surjective (algebraMap A k)) : Prop :=
      ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
        ambientCoordinates G a c k (AlgebraicClosure k) u ∉ identityPrime G a c k hε ∧
        Function.Surjective (neighborhoodComparison G a c u) ∧
        (initialNeighborhoodCounit G a c hε u hu).comp
          (neighborhoodComparison G a c u) = neighborhoodCounit G a c hε u hu ∧
        (∀ x : B, initialNeighborhoodCotangentEquiv G a c hε u hu
          (IdentityDifferential.d (Neighborhood G a c u)
            (initialNeighborhoodCounit G a c hε u hu)
              (algebraMap _ (Neighborhood G a c u)
                (algebraMap B (Initial G a c) x))) =
          IdentityDifferential.d B (counit (A := A) B) x) ∧
        (∀ f : G.Ring, neighborhoodCounit G a c hε u hu
          (algebraMap _ (CoordinateAmbient G a c u)
            (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f))) =
          counit (A := A) B (MvPolynomial.aeval G.val f)) ∧
        (∀ x : Ambient G a c, neighborhoodCotangentEquiv G a c hε u hu
          (IdentityDifferential.d (CoordinateAmbient G a c u)
            (neighborhoodCounit G a c hε u hu)
              (algebraMap _ (CoordinateAmbient G a c u) x)) =
          IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x) ∧
        ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
        ∃ b : Module.Basis (Fin d) (CoordinateCenter G a c k u)
          (LocalizedModule (Submonoid.powers
            (ambientCoordinates G a c k (AlgebraicClosure k) u))
              (residueCenterExtension G a c k hk).Cotangent),
          ∀ i, centerGenerators G a c k (j i) ∈ integralIdeal G a c k (AlgebraicClosure k) ∧
            b i = LocalizedModule.mkLinearMap (Submonoid.powers
              (ambientCoordinates G a c k (AlgebraicClosure k) u))
                (residueCenterExtension G a c k hk).Cotangent
                  (residueConormalGenerators G a c k hk (j i))

theorem identityNeighborhood_exists (hk : Function.Surjective (algebraMap A k))
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    IdentityNeighborhood G a c k hε hk := by
  obtain ⟨u, h, hu, d, j, b, hb⟩ := exists_identityConormal_basis G a c k hε hk hreflect
  exact ⟨u, hu, h, neighborhoodComparison_surjective G a c u,
    neighborhoodComparison_counit G a c hε u hu,
    initialNeighborhoodCotangentEquiv_d G a c hε u hu,
    neighborhoodCounit_polynomial G a c hε u hu,
    neighborhoodCotangentEquiv_d G a c hε u hu, d, j, b, hb⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage selects an identity-compatible integral neighborhood
and conormal basis, derives the additional counit unit from its DVR
reduction, and retains all counit and augmented differential coordinates. -/
theorem geometricDilatationStage_identityConormalNeighborhood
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
        Center.IdentityNeighborhood G a c κ hε D.reduction_surjective := by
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
  obtain ⟨r, a, c, _, _, hε, _⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hreflect : ∀ x : A, algebraMap A κ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq, ← D.reduction_kernel]
    exact hx
  exact ⟨r, a, c, hε, Center.identityNeighborhood_exists G a c κ hε
    D.reduction_surjective hreflect⟩

end LocalDensityMass.BasedLattice
