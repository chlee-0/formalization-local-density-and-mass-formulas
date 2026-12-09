import LocalDensityMass.Geometry.Smoothening.AdaptedIdentityCotangent

/-! The final ambient differential basis and its integral coefficient
functions. Evaluation at the retained counit gives the same augmented-coordinate
Jacobian, so its unit minor lifts to an ambient function. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AmbientDifferentialCoordinates
open AffineEtaleReduction
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
variable {ι : Type*}

/-- Formal étaleness transports the ambient basis. -/
def etaleBasis [Algebra.FormallyEtale R S] (b : Module.Basis ι R Ω[R⁄A]) :
    Module.Basis ι S Ω[S⁄A] :=
  (b.baseChange S).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A R S)

theorem etaleBasis_apply [Algebra.FormallyEtale R S] (b : Module.Basis ι R Ω[R⁄A])
    (x : ι → R) (hb : ∀ i, b i = KaehlerDifferential.D A R (x i)) (i : ι) :
    etaleBasis (S := S) b i = KaehlerDifferential.D A S (algebraMap R S (x i)) := by
  rw [etaleBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply, hb]
  apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A R S).symm.injective
  rw [LinearEquiv.symm_apply_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The augmentation of an ambient basis, with its scalar map. -/
def augmentedBasis (b : Module.Basis ι R Ω[R⁄A]) (ε : R →ₐ[A] A) :
    Module.Basis ι A (IdentityDifferential.Module R ε) := by
  letI : Algebra R A := ε.toAlgebra
  exact b.baseChange A

theorem augmentedBasis_apply (b : Module.Basis ι R Ω[R⁄A]) (ε : R →ₐ[A] A) (i : ι) :
    augmentedBasis b ε i =
      (letI : Algebra R A := ε.toAlgebra; (1 : A) ⊗ₜ[R] b i) := by
  letI : Algebra R A := ε.toAlgebra
  change (b.baseChange A) i = _
  rw [Module.Basis.baseChange_apply]

/-- Coefficients in the ambient basis evaluate to coefficients in its
augmentation. No differential cancellation or flatness is used. -/
theorem coefficient_counit (b : Module.Basis ι R Ω[R⁄A]) (ε : R →ₐ[A] A) (x : R) (i : ι) :
    ε (b.repr (KaehlerDifferential.D A R x) i) =
      (augmentedBasis b ε).repr (IdentityDifferential.d R ε x) i := by
  letI : Algebra R A := ε.toAlgebra
  change ε (b.repr (KaehlerDifferential.D A R x) i) =
    (b.baseChange A).repr ((1 : A) ⊗ₜ[R] KaehlerDifferential.D A R x) i
  rw [Module.Basis.baseChange_repr_tmul]
  change _ = ε _ * 1
  rw [mul_one]

/-- Basis coefficients of the universal differential are genuine derivations. -/
def coordinateDerivation (b : Module.Basis ι R Ω[R⁄A]) (i : ι) : Derivation A R R :=
  (b.coord i).compDer (KaehlerDifferential.D A R)

theorem coordinateDerivation_apply (b : Module.Basis ι R Ω[R⁄A]) (i : ι) (x : R) :
    coordinateDerivation b i x = b.repr (KaehlerDifferential.D A R x) i := rfl

end LocalDensityMass.AmbientDifferentialCoordinates

namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
@[reducible] def finalAmbientQuotientRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def finalAmbientRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def finalCoordinateRing (u : Ambient G a c) : CommRing (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def finalCoordinateAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def finalCoordinateBaseAlgebra (u : Ambient G a c) :
    Algebra A (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra

/-- The final u/v open is formally étale over the same old ambient chart. -/
def finalAmbientEtale (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u) :
    Algebra.FormallyEtale (Ambient G a c) (Localization.Away v) := by
  letI : Algebra.FormallyEtale (Ambient G a c) (Center.CoordinateAmbient G a c u) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers u)
  letI : Algebra.FormallyEtale (Center.CoordinateAmbient G a c u) (Localization.Away v) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers v)
  exact Algebra.FormallyEtale.comp (Ambient G a c) (Center.CoordinateAmbient G a c u) (Localization.Away v)

/-- Final ambient differentials have the old complementary-coordinate basis. -/
def finalAmbientBasis (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u) :
    Module.Basis ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))
      (Localization.Away v) Ω[Localization.Away v⁄A] := by
  letI := finalAmbientEtale G a c u v
  exact AmbientDifferentialCoordinates.etaleBasis (ambientDifferentialBasis G a c)

theorem finalAmbientBasis_apply (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    finalAmbientBasis G a c u v i = KaehlerDifferential.D A (Localization.Away v)
      (algebraMap _ (Localization.Away v) (algebraMap _ (Center.CoordinateAmbient G a c u)
        ((ambientPresentation G a c).val i))) := by
  letI := finalAmbientEtale G a c u v
  have h := AmbientDifferentialCoordinates.etaleBasis_apply (S := Localization.Away v)
    (ambientDifferentialBasis G a c) (fun i => (ambientPresentation G a c).val i)
    (ambientDifferentialBasis_apply G a c) i
  exact h.trans (congrArg (KaehlerDifferential.D A (Localization.Away v))
    (IsScalarTower.algebraMap_apply (Ambient G a c) (Center.CoordinateAmbient G a c u)
      (Localization.Away v) _))

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
@[reducible] def derivativeQuotientRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def derivativeAmbientRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def derivativeCoordinateRing (u : Ambient G a c) : CommRing (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def derivativeCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def derivativeCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra

/-- The coordinate dual of the real ambient differential basis is a genuine
A-derivation on the entire final integral open. -/
def finalCoordinateDerivation (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    Derivation A (Localization.Away v) (Localization.Away v) :=
  AmbientDifferentialCoordinates.coordinateDerivation (finalAmbientBasis G a c u v) i

theorem finalCoordinateDerivation_apply (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) (x : Localization.Away v) :
    finalCoordinateDerivation G a c u v i x =
      (finalAmbientBasis G a c u v).repr (KaehlerDifferential.D A (Localization.Away v) x) i := rfl

/-- Each literal complementary coordinate has its standard derivative vector. -/
theorem finalCoordinateDerivation_coordinate (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (i j : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    finalCoordinateDerivation G a c u v i
      (algebraMap _ (Localization.Away v) (algebraMap _ (Center.CoordinateAmbient G a c u)
        ((ambientPresentation G a c).val j))) = Finsupp.single j 1 i := by
  rw [finalCoordinateDerivation_apply, ← finalAmbientBasis_apply, Module.Basis.repr_self]

end LocalDensityMass.IdentityJacobianChart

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
@[reducible] def ambientJacobianClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def ambientJacobianClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def ambientJacobianClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def ambientJacobianClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance ambientJacobianClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def ambientJacobianQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def ambientJacobianAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def ambientJacobianCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def ambientJacobianCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def ambientJacobianCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def ambientJacobianCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def ambientJacobianCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def ambientJacobianCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def ambientJacobianCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
local instance ambientJacobianCoordinateTower (u : Ambient G a c) :
    IsScalarTower A k (k ⊗[A] CoordinateAmbient G a c u) :=
  TensorProduct.isScalarTower_left
local instance ambientJacobianResidueAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) : Algebra (k ⊗[A] Ambient G a c) (localResidueExtension G a c k hk u).Ring :=
  inferInstanceAs (Algebra (k ⊗[A] Ambient G a c)
    (Localization.Away (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)))


variable [Fintype k]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

local instance ambientJacobianFinalRing (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    CommRing (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (CommRing (k ⊗[A] Localization.Away v))
local instance ambientJacobianFinalAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    Algebra k (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (Algebra k (k ⊗[A] Localization.Away v))

/-- The final ambient basis augments to the finite integral cotangent basis. -/
theorem finalAmbientBasis_augmented (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    AmbientDifferentialCoordinates.augmentedBasis (finalAmbientBasis G a c u v)
      (adaptedCounit G a c hε u hu v hvunit) = adaptedAugmentedBasis G a c hε u hu v hvunit := by
  letI : Algebra (Localization.Away v) A := (adaptedCounit G a c hε u hu v hvunit).toAlgebra
  ext i
  rw [AmbientDifferentialCoordinates.augmentedBasis_apply, finalAmbientBasis_apply,
    adaptedAugmentedBasis_apply]
  rfl

/-- The real coefficient function of every final coordinate differential has
exactly the augmented counit coefficient. -/
theorem finalCoefficient_counit (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) (x : Localization.Away v)
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    adaptedCounit G a c hε u hu v hvunit
      ((finalAmbientBasis G a c u v).repr (KaehlerDifferential.D A (Localization.Away v) x) i) =
      (adaptedAugmentedBasis G a c hε u hu v hvunit).repr
        (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) x) i := by
  rw [AmbientDifferentialCoordinates.coefficient_counit, finalAmbientBasis_augmented]


/-- The ambient determinant of the selected equation coordinate
 derivatives. It is an element of the final integral open. -/
def finalJacobianMinor (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    Localization.Away v :=
  Matrix.det (fun i z => finalCoordinateDerivation G a c u v (t z)
    (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
      (centerGenerators G a c k (j i)))))

omit [Fintype k] in
/-- Its counit is the augmented-coordinate minor. -/
theorem finalJacobianMinor_counit (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    adaptedCounit G a c hε u hu v hvunit (finalJacobianMinor G a c k u v j t) =
      Matrix.det (fun i z => (adaptedAugmentedBasis G a c hε u hu v hvunit).repr
        (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
          (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
            (centerGenerators G a c k (j i))))) (t z)) := by
  let M : Matrix (Fin d) (Fin d) (Localization.Away v) :=
    fun i z => finalCoordinateDerivation G a c u v (t z)
      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
        (centerGenerators G a c k (j i))))
  have he := RingHom.map_det (adaptedCounit G a c hε u hu v hvunit).toRingHom M
  change adaptedCounit G a c hε u hu v hvunit (Matrix.det M) = _
  refine he.trans ?_
  apply congrArg Matrix.det
  ext i z
  change adaptedCounit G a c hε u hu v hvunit
    (finalCoordinateDerivation G a c u v (t z)
      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
        (centerGenerators G a c k (j i))))) = _
  rw [finalCoordinateDerivation_apply, finalCoefficient_counit]

variable [Algebra.FiniteType A B]

/-- Same final ideals and selected equations, now with the ambient
coefficient functions and a determinant whose integral counit is a unit. -/
def AdaptedAmbientNeighborhood (hk : Function.Surjective (algebraMap A k)) (π : A) : Prop :=
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ hv : localCoordinates G a c k u v = 1,
      ∃ hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
      RingHom.ker (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v
        (hv.symm ▸ isUnit_one)).toRingHom =
      (Ideal.span {algebraMap A (CoordinateAmbient G a c u) π} ⊔
        Ideal.span (Set.range (fun i : Fin d =>
          algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
            (centerGenerators G a c k (j i))))).map
        (algebraMap (CoordinateAmbient G a c u) (Localization.Away v)) ∧
      (adaptedResidueExtension G a c k hk u v hv).ker =
        Ideal.span (Set.range (fun i : Fin d => (adaptedEquations G a c k hk u v hv (j i)).val)) ∧
      ∃ b : Module.Basis (Fin d) (CoordinateCenter G a c k u)
        (adaptedResidueExtension G a c k hk u v hv).Cotangent,
        (∀ i, b i = adaptedConormalGenerators G a c k hk u v hv (j i)) ∧
        LinearIndependent (CoordinateCenter G a c k u) (fun i =>
          (adaptedResidueExtension G a c k hk u v hv).cotangentComplex (b i)) ∧
        ∃ l : (adaptedResidueExtension G a c k hk u v hv).CotangentSpace →ₗ[CoordinateCenter G a c k u]
          (Fin d →₀ CoordinateCenter G a c k u),
          (∀ i, l ((adaptedResidueExtension G a c k hk u v hv).cotangentComplex (b i)) = Finsupp.single i 1)
        ∧ LinearIndependent k (fun i => adaptedIdentityDifferential G a c k hε hk u hu v hv (j i))
        ∧ (∀ x : Ambient G a c,
            adaptedCounit G a c hε u hu v hvunit
              (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x)) =
            chartCounit G a c hε x)
        ∧ ((coordinateIdentity G a c k hε u hu).restrictScalars A).comp
            (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v (hv.symm ▸ isUnit_one)) =
          (Algebra.ofId A k).comp (adaptedCounit G a c hε u hu v hvunit)
        ∧ (∀ x : Ambient G a c,
            adaptedCotangentEquiv G a c hε u hu v hvunit
              (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
                (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x))) =
            IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x)
        ∧ (∀ i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
            adaptedAugmentedBasis G a c hε u hu v hvunit i =
              IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
                (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
                  ((ambientPresentation G a c).val i))))
        ∧ (∀ i : Fin d, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
              (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
                (centerGenerators G a c k (j i)))) = π * z)
        ∧ ∃ p : AdaptedIdentitySpace G a c k hε hk u hu v hv →ₗ[k] (Fin d →₀ k),
            (∀ i, p (adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) = Finsupp.single i 1) ∧
            LinearIndependent k (fun i => adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) ∧
            (∀ i, adaptedIdentityCotangentEquiv G a c k hε hk u hu v hv hvunit
              (adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) =
              adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) ∧
            ∃ q : AdaptedScalarCotangent G a c k hε u hu v hvunit →ₗ[k] (Fin d →₀ k),
              (∀ i, q (adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) = Finsupp.single i 1) ∧
              ∃ t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
                IsUnit (Matrix.det (fun i j' =>
                  (adaptedAugmentedBasis G a c hε u hu v hvunit).repr
                    (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
                      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
                        (centerGenerators G a c k (j i))))) (t j')))
 ∧
                IsUnit (adaptedCounit G a c hε u hu v hvunit (finalJacobianMinor G a c k u v j t)) ∧
                (∀ x : Localization.Away v, ∀ i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
                  adaptedCounit G a c hε u hu v hvunit (finalCoordinateDerivation G a c u v i x) =
                    (adaptedAugmentedBasis G a c hε u hu v hvunit).repr
                      (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) x) i) ∧
                (∀ i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
                  finalAmbientBasis G a c u v i = KaehlerDifferential.D A (Localization.Away v)
                    (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
                      ((ambientPresentation G a c).val i))))

theorem adaptedAmbientNeighborhood_exists
    (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    AdaptedAmbientNeighborhood G a c k hε hk π := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl,
    hi, hcounit, hpoint, hcot, hbasis, hdiv, p, hp, hscalar, he, q, hq, t, ht⟩ :=
    adaptedScalarNeighborhood_exists G a c k hε hk π hker hreflect
  refine ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl,
    hi, hcounit, hpoint, hcot, hbasis, hdiv, p, hp, hscalar, he, q, hq, t, ht, ?_, ?_, ?_⟩
  · rw [finalJacobianMinor_counit]
    exact ht
  · intro x i
    rw [finalCoordinateDerivation_apply, finalCoefficient_counit]
  · exact finalAmbientBasis_apply G a c u v

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives the final adapted ideals and selected conormal basis together
with the ambient differential basis, coordinate derivations and unit-counit determinant. -/
theorem geometricDilatationStage_adaptedAmbientJacobian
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
        Center.AdaptedAmbientNeighborhood G a c κ hε D.reduction_surjective D.uniformizer := by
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
  exact ⟨r, a, c, hε, Center.adaptedAmbientNeighborhood_exists G a c κ hε
    D.reduction_surjective D.uniformizer D.reduction_kernel hreflect⟩

end LocalDensityMass.BasedLattice
