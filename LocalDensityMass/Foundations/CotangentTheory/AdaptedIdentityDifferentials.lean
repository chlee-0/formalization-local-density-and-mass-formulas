import LocalDensityMass.Foundations.CotangentTheory.AdaptedConormalPresentation

/-! Identity fibers of the final adapted differential family. The split
projection is changed to the residue identity, and the same final integral open
retains its augmentation and augmented cotangents. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SplitDifferentialFiber
universe u v w
variable {R : Type u} {S : Type v} {M : Type w}
  [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
variable {ι : Type*} (x : ι → M) (l : M →ₗ[R] (ι →₀ R))

/-- The split projection survives arbitrary scalar change. -/
def coordinates : (S ⊗[R] M) →ₗ[S] (ι →₀ S) :=
  ((Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).baseChange S).repr.toLinearMap.comp
    (l.baseChange S)

theorem coordinates_apply (hl : ∀ i, l (x i) = Finsupp.single i 1) (i : ι) :
    coordinates (S := S) l (1 ⊗ₜ[R] x i) = Finsupp.single i 1 := by
  classical
  change ((Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).baseChange S).repr
    ((l.baseChange S) (1 ⊗ₜ[R] x i)) = _
  rw [LinearMap.baseChange_tmul, hl]
  have he : ((Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).baseChange S) i =
      (1 : S) ⊗ₜ[R] Finsupp.single i 1 := by
    rw [Module.Basis.baseChange_apply]
    rfl
  rw [← he]
  exact ((Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).baseChange S).repr_self i

/-- A retained left projection, rather than a flatness assumption, proves
independence at the scalar-changed point. -/
theorem linearIndependent (hl : ∀ i, l (x i) = Finsupp.single i 1) :
    LinearIndependent S (fun i => (1 : S) ⊗ₜ[R] x i) := by
  apply LinearIndependent.of_comp (coordinates (S := S) l)
  have he : (coordinates (S := S) l) ∘ (fun i => (1 : S) ⊗ₜ[R] x i) =
      (Finsupp.basisSingleOne : Module.Basis ι S (ι →₀ S)) := by
    funext i
    exact coordinates_apply x l hl i
  rw [he]
  exact Module.Basis.linearIndependent _

end LocalDensityMass.SplitDifferentialFiber

namespace LocalDensityMass.IdentityDifferentialFiber
universe u v w
variable {k : Type u} {T : Type v} [CommRing k] [CommRing T] [Algebra k T]
variable (P : Algebra.Extension.{w} k T) (β : T →ₐ[k] k)

abbrev Space :=
  letI : Algebra T k := β.toAlgebra
  k ⊗[T] P.CotangentSpace

def vector (x : P.CotangentSpace) : Space P β := by
  letI : Algebra T k := β.toAlgebra
  exact 1 ⊗ₜ[T] x

theorem split {ι : Type*} (x : ι → P.CotangentSpace)
    (l : P.CotangentSpace →ₗ[T] (ι →₀ T))
    (hl : ∀ i, l (x i) = Finsupp.single i 1) :
    LinearIndependent k (fun i => vector P β (x i)) ∧
      ∃ p : Space P β →ₗ[k] (ι →₀ k), ∀ i, p (vector P β (x i)) = Finsupp.single i 1 := by
  letI : Algebra T k := β.toAlgebra
  exact ⟨SplitDifferentialFiber.linearIndependent (S := k) x l hl,
    SplitDifferentialFiber.coordinates (S := k) l, SplitDifferentialFiber.coordinates_apply x l hl⟩

end LocalDensityMass.IdentityDifferentialFiber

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
@[reducible] def adaptedIdentityClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def adaptedIdentityClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def adaptedIdentityClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def adaptedIdentityClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance adaptedIdentityClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def adaptedIdentityQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def adaptedIdentityAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def adaptedIdentityCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def adaptedIdentityCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def adaptedIdentityCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def adaptedIdentityCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def adaptedIdentityCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def adaptedIdentityCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def adaptedIdentityCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
local instance adaptedIdentityCoordinateTower (u : Ambient G a c) :
    IsScalarTower A k (k ⊗[A] CoordinateAmbient G a c u) :=
  TensorProduct.isScalarTower_left
local instance adaptedIdentityResidueAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) : Algebra (k ⊗[A] Ambient G a c) (localResidueExtension G a c k hk u).Ring :=
  inferInstanceAs (Algebra (k ⊗[A] Ambient G a c)
    (Localization.Away (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)))


variable [Fintype k]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

local instance adaptedIdentityFinalRing (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    CommRing (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (CommRing (k ⊗[A] Localization.Away v))
local instance adaptedIdentityFinalAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    Algebra k (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (Algebra k (k ⊗[A] Localization.Away v))

/-- Extend the same counit through the final center-valued-one shrinking. -/
def adaptedCounit (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    Localization.Away v →ₐ[A] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers v)
    (f := neighborhoodCounit G a c hε u hu) (by
      rintro ⟨_, j, rfl⟩
      simpa only [map_pow] using hvunit.pow j)

theorem adaptedCounit_apply (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (x : CoordinateAmbient G a c u) :
    adaptedCounit G a c hε u hu v hvunit (algebraMap _ (Localization.Away v) x) =
      neighborhoodCounit G a c hε u hu x := IsLocalization.lift_eq _ _

theorem adaptedCounit_coordinate (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (x : Ambient G a c) :
    adaptedCounit G a c hε u hu v hvunit
      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x)) =
      chartCounit G a c hε x := by
  rw [adaptedCounit_apply, neighborhoodCounit_apply]

/-- The final localization preserves the same augmented cotangent module. -/
def adaptedCotangentEquiv (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) ≃ₗ[A]
      IdentityDifferential.Module (Ambient G a c) (chartCounit G a c hε) := by
  letI : Algebra.FormallyEtale (CoordinateAmbient G a c u) (Localization.Away v) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers v)
  exact (IdentityDifferential.etaleCotangentEquiv (CoordinateAmbient G a c u)
    (neighborhoodCounit G a c hε u hu) (adaptedCounit G a c hε u hu v hvunit)
    (by apply AlgHom.ext; intro x; exact adaptedCounit_apply G a c hε u hu v hvunit x)).trans
      (neighborhoodCotangentEquiv G a c hε u hu)

theorem adaptedCotangentEquiv_d (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (x : Ambient G a c) :
    adaptedCotangentEquiv G a c hε u hu v hvunit
      (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
        (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x))) =
      IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x := by
  simp only [adaptedCotangentEquiv, LinearEquiv.trans_apply]
  rw [IdentityDifferential.etaleCotangentEquiv_d, neighborhoodCotangentEquiv_d]

/-- The complementary old-chart coordinates give a finite basis of
the augmented cotangent module on the same final integral open. -/
def adaptedAugmentedBasis (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    Module.Basis ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)) A
      (IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)) := by
  letI : Algebra (Ambient G a c) A := (chartCounit G a c hε).toAlgebra
  exact ((ambientDifferentialBasis G a c).baseChange A).map
    (adaptedCotangentEquiv G a c hε u hu v hvunit).symm

theorem adaptedAugmentedBasis_apply (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    adaptedAugmentedBasis G a c hε u hu v hvunit i =
      IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
        (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
          ((ambientPresentation G a c).val i))) := by
  letI : Algebra (Ambient G a c) A := (chartCounit G a c hε).toAlgebra
  have he := congrArg (adaptedCotangentEquiv G a c hε u hu v hvunit).symm
    (adaptedCotangentEquiv_d G a c hε u hu v hvunit ((ambientPresentation G a c).val i))
  rw [LinearEquiv.symm_apply_apply] at he
  change (adaptedCotangentEquiv G a c hε u hu v hvunit).symm
    (((ambientDifferentialBasis G a c).baseChange A) i) = _
  rw [Module.Basis.baseChange_apply, ambientDifferentialBasis_apply]
  exact he.symm

/-- The final integral point has exactly the reduction of the retained counit
as its center identity, on all coordinates of the final open. -/
theorem adaptedIdentity_integralPoint (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    ((coordinateIdentity G a c k hε u hu).restrictScalars A).comp
      (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v (hv.symm ▸ isUnit_one)) =
    (Algebra.ofId A k).comp (adaptedCounit G a c hε u hu v hvunit) := by
  apply IsLocalization.algHom_ext (R := A) (A := CoordinateAmbient G a c u) (Submonoid.powers v)
  apply AlgHom.ext
  intro x
  change coordinateIdentity G a c k hε u hu
    (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v (hv.symm ▸ isUnit_one)
      (algebraMap _ (Localization.Away v) x)) =
    algebraMap A k (adaptedCounit G a c hε u hu v hvunit (algebraMap _ (Localization.Away v) x))
  rw [AdaptedIdealGeneration.localizedPoint_apply, adaptedCounit_apply]
  exact AlgHom.congr_fun (coordinateIdentity_localCoordinates G a c k hε u hu) x

/-- Every center generator has a pi-divisible retained integral
counit value, supplying the augmentation coordinates for later divisions. -/
theorem adaptedCounit_generator_divisible (hk : Function.Surjective (algebraMap A k))
    (π : A) (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (i : Fin (centerGeneratorCount G a c k)) :
    ∃ z : A, adaptedCounit G a c hε u hu v hvunit
      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
        (centerGenerators G a c k i))) = π * z := by
  apply Ideal.mem_span_singleton.mp
  rw [← hker]
  have he := AlgHom.congr_fun (adaptedIdentity_integralPoint G a c k hε u hu v hv hvunit)
    (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
      (centerGenerators G a c k i)))
  change coordinateIdentity G a c k hε u hu
    (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v (hv.symm ▸ isUnit_one)
      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
        (centerGenerators G a c k i)))) =
    algebraMap A k (adaptedCounit G a c hε u hu v hvunit
      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
        (centerGenerators G a c k i)))) at he
  rw [AdaptedIdealGeneration.localizedPoint_apply, selectedGenerator_zero G a c k hk u i,
    map_zero] at he
  exact he.symm

/-- Identity fiber of the final residue cotangent space. -/
abbrev AdaptedIdentitySpace (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :=
  IdentityDifferentialFiber.Space (adaptedResidueExtension G a c k hk u v hv)
    (coordinateIdentity G a c k hε u hu)

/-- The same selected equation differential evaluated in that fiber. -/
def adaptedIdentityDifferential (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1)
    (i : Fin (centerGeneratorCount G a c k)) : AdaptedIdentitySpace G a c k hε hk u hu v hv :=
  IdentityDifferentialFiber.vector (adaptedResidueExtension G a c k hk u v hv)
    (coordinateIdentity G a c k hε u hu)
    ((adaptedResidueExtension G a c k hk u v hv).cotangentComplex
      (adaptedConormalGenerators G a c k hk u v hv i))

/-- Split center coordinates give independent selected differentials
at the identity, with a residue-field coordinate projection. -/
theorem adaptedIdentity_split (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1)
    (d : ℕ) (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (l : (adaptedResidueExtension G a c k hk u v hv).CotangentSpace →ₗ[CoordinateCenter G a c k u]
      (Fin d →₀ CoordinateCenter G a c k u))
    (hl : ∀ i, l ((adaptedResidueExtension G a c k hk u v hv).cotangentComplex
      (adaptedConormalGenerators G a c k hk u v hv (j i))) = Finsupp.single i 1) :
    LinearIndependent k (fun i => adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) ∧
      ∃ p : AdaptedIdentitySpace G a c k hε hk u hu v hv →ₗ[k] (Fin d →₀ k),
        ∀ i, p (adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) = Finsupp.single i 1 :=
  IdentityDifferentialFiber.split (adaptedResidueExtension G a c k hk u v hv)
    (coordinateIdentity G a c k hε u hu) _ l hl

variable [Algebra.FiniteType A B]

/-- All final ideal, conormal and center splitting data are retained at the
same identity fiber. No identity-independence certificate is supplied. -/
def AdaptedIdentityNeighborhood (hk : Function.Surjective (algebraMap A k)) (π : A) : Prop :=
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
            ∀ i, p (adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) = Finsupp.single i 1

theorem adaptedIdentityNeighborhood_exists
    (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    AdaptedIdentityNeighborhood G a c k hε hk π := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl⟩ :=
    adaptedDifferentialNeighborhood_exists G a c k hε hk π hker hreflect
  have hs := adaptedIdentity_split G a c k hε hk u hu v hv d j l (by
    intro i
    rw [← hb i]
    exact hl i)
  exact ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl, hs.1,
    adaptedCounit_coordinate G a c hε u hu v hvunit,
    adaptedIdentity_integralPoint G a c k hε u hu v hv hvunit,
    adaptedCotangentEquiv_d G a c hε u hu v hvunit,
    adaptedAugmentedBasis_apply G a c hε u hu v hvunit,
    fun i => adaptedCounit_generator_divisible G a c k hε hk π hker u hu v hv hvunit (j i), hs.2⟩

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
with split independent differentials in the residue identity fiber. -/
theorem geometricDilatationStage_adaptedIdentityDifferentials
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
        Center.AdaptedIdentityNeighborhood G a c κ hε D.reduction_surjective D.uniformizer := by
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
  exact ⟨r, a, c, hε, Center.adaptedIdentityNeighborhood_exists G a c κ hε
    D.reduction_surjective D.uniformizer D.reduction_kernel hreflect⟩

end LocalDensityMass.BasedLattice
