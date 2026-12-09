import LocalDensityMass.Geometry.Smoothening.AdaptedFullJacobianCotangent

/-! Successor counits on adapted identity charts. Cancellation is in the
integral point target. No cancellation in a differential module is used. -/
noncomputable section
namespace LocalDensityMass.AugmentedLocalizationComparison
open AffineEtaleReduction
universe u
variable {A R T : Type u} [CommRing A] [CommRing R] [CommRing T]
  [Algebra A R] [Algebra A T]
variable (f : R →ₐ[A] T) (εR : R →ₐ[A] A) (εT : T →ₐ[A] A)
variable (hf : εT.comp f = εR) (d : R) (hd : IsUnit (εR d))

include hf hd in
/-- Compatibility derives the image denominator's unit counit value. -/
theorem mappedPointUnit : IsUnit (εT (f d)) := by
  change IsUnit ((εT.comp f) d)
  rw [hf]
  exact hd

/-- Source and target identity opens use their canonical scalar maps. -/
def localizedCounit : Localization.Away d →ₐ[A] A :=
  DilatationLocalization.awayPoint A R d _ εR hd

def targetPoint : Localization.Away (f d) →ₐ[A] A :=
  DilatationLocalization.awayPoint A T (f d) _ εT (mappedPointUnit f εR εT hf d hd)

def comparison : Localization.Away d →ₐ[A] Localization.Away (f d) :=
  IsLocalization.Away.mapₐ _ _ f d

@[simp] theorem comparison_coefficient (x : R) :
    comparison f d (algebraMap R (Localization.Away d) x) =
      algebraMap T (Localization.Away (f d)) (f x) := by
  change IsLocalization.Away.map _ _ f.toRingHom d (algebraMap R (Localization.Away d) x) = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

/-- Equality on all integral coordinates survives the localization. -/
theorem point_square : (targetPoint f εR εT hf d hd).comp (comparison f d) =
    localizedCounit εR d hd := by
  apply IsLocalization.algHom_ext (Submonoid.powers d)
  apply AlgHom.ext
  intro x
  change targetPoint f εR εT hf d hd (comparison f d (algebraMap R (Localization.Away d) x)) = _
  rw [comparison_coefficient]
  change DilatationLocalization.awayPoint A T (f d) _ εT _ (algebraMap T _ (f x)) =
    DilatationLocalization.awayPoint A R d _ εR hd (algebraMap R _ x)
  rw [DilatationLocalization.awayPoint_apply, DilatationLocalization.awayPoint_apply]
  exact AlgHom.congr_fun hf x

/-- Formal etaleness retains the target identity module through this open. -/
def targetCotangentEquiv : IdentityDifferential.Module (Localization.Away (f d))
    (targetPoint f εR εT hf d hd) ≃ₗ[A] IdentityDifferential.Module T εT := by
  letI : Algebra.FormallyEtale T (Localization.Away (f d)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (f d))
  exact IdentityDifferential.etaleCotangentEquiv T εT _ (by
    apply AlgHom.ext
    intro x
    exact DilatationLocalization.awayPoint_apply A T (f d) _ εT
      (mappedPointUnit f εR εT hf d hd) x)

theorem targetCotangentEquiv_d (x : T) :
    targetCotangentEquiv f εR εT hf d hd
      (IdentityDifferential.d _ (targetPoint f εR εT hf d hd)
        (algebraMap T (Localization.Away (f d)) x)) = IdentityDifferential.d T εT x := by
  letI : Algebra.FormallyEtale T (Localization.Away (f d)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (f d))
  exact IdentityDifferential.etaleCotangentEquiv_d T εT _ _ x

end LocalDensityMass.AugmentedLocalizationComparison
namespace LocalDensityMass.CompleteJacobianChart
open AffineEtaleReduction
universe u
variable {A R T S : Type u} [CommRing A] [CommRing R] [CommRing T] [CommRing S]
  [Algebra A R] [Algebra A T] [Algebra A S]
variable {ι ρ : Type*} [Finite ι] [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι)
variable (ε : R →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c))))
variable (f : R →ₐ[A] T) (εT : T →ₐ[A] A) (hf : εT.comp f = ε)
variable (e : Open Q c ≃ₐ[A] S)

/-- The comparison on the full divided chart, with minor image. -/
def successorComparison : S →ₐ[A] Localization.Away
    (f (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c))) :=
  (AugmentedLocalizationComparison.comparison f _).comp e.symm.toAlgHom

def successorPoint := AugmentedLocalizationComparison.targetPoint f ε εT hf
  (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c)) hε

omit [Finite ι] in
theorem successorComparison_coefficient (x : R) :
    successorComparison Q c f e (e (algebraMap R (Open Q c) x)) =
      algebraMap T _ (f x) := by
  change AugmentedLocalizationComparison.comparison f _ (e.symm (e _)) = _
  rw [AlgEquiv.symm_apply_apply, AugmentedLocalizationComparison.comparison_coefficient]

omit [Finite ι] in
/-- The transported full divided point is exactly the same target counit
through the comparison, on the entire open. -/
theorem successorPoint_square :
    (successorPoint Q c ε hε f εT hf).comp (successorComparison Q c f e) =
      transportedCounit Q c ε hε e := by
  have hs := AugmentedLocalizationComparison.point_square f ε εT hf
    (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c)) hε
  change _ = (counit Q c ε hε).comp e.symm.toAlgHom
  rw [successorPoint, successorComparison, ← AlgHom.comp_assoc, hs]
  congr 1

/-- Full divided coordinates induce the target identity differential map. -/
def successorDifferential : IdentityDifferential.Module S (transportedCounit Q c ε hε e) →ₗ[A]
    IdentityDifferential.Module T εT :=
  (AugmentedLocalizationComparison.targetCotangentEquiv f ε εT hf _ hε).toLinearMap.comp
    (IdentityDifferential.map S (transportedCounit Q c ε hε e)
      (successorPoint Q c ε hε f εT hf) (successorComparison Q c f e)
      (successorPoint_square Q c ε hε f εT hf e))

omit [Finite ι] in
/-- ALL raw old/divided coordinates keep their literal differential images. -/
theorem successorDifferential_coefficient (x : R) :
    successorDifferential Q c ε hε f εT hf e
      (IdentityDifferential.d S (transportedCounit Q c ε hε e)
        (e (algebraMap R (Open Q c) x))) = IdentityDifferential.d T εT (f x) := by
  let d : R := MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c)
  let q := AugmentedLocalizationComparison.targetCotangentEquiv f ε εT hf d hε
  have hm := IdentityDifferential.map_d S (transportedCounit Q c ε hε e)
    (successorPoint Q c ε hε f εT hf) (successorComparison Q c f e)
    (successorPoint_square Q c ε hε f εT hf e) (e (algebraMap R (Open Q c) x))
  have hc := congrArg
    (IdentityDifferential.d (Localization.Away (f d)) (successorPoint Q c ε hε f εT hf))
    (successorComparison_coefficient Q c f e x)
  exact (congrArg q (hm.trans hc)).trans
    (AugmentedLocalizationComparison.targetCotangentEquiv_d f ε εT hf d hε (f x))

/-- Concrete entire-point compatibility and differential comparison
on the complete-minor chart and target image open. -/
def SuccessorConclusion : Prop :=
  (successorPoint Q c ε hε f εT hf).comp (successorComparison Q c f e) =
    transportedCounit Q c ε hε e ∧
  ∀ x : R, successorDifferential Q c ε hε f εT hf e
    (IdentityDifferential.d S (transportedCounit Q c ε hε e)
      (e (algebraMap R (Open Q c) x))) = IdentityDifferential.d T εT (f x)

omit [Finite ι] in
theorem successorConclusion : SuccessorConclusion Q c ε hε f εT hf e :=
  ⟨successorPoint_square Q c ε hε f εT hf e,
    successorDifferential_coefficient Q c ε hε f εT hf e⟩

end LocalDensityMass.CompleteJacobianChart

namespace LocalDensityMass.AffineEtaleReduction.Chain
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A)

/-- The same recursive subgroup comparison preserves its group counit. -/
theorem stepMap_counit :
    (counit (A := A) (step F k K hk π hker hπ G).carrier).comp
      (stepMap F k K hk π hker hπ G) = counit (A := A) G.carrier := by
  letI := stepMap_isMonHom F k K hk π hker hπ G
  exact counit_comp G.carrier _

end LocalDensityMass.AffineEtaleReduction.Chain
namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType A B]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k] [Fintype k]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
  fullJacobianCenterClosureTower
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
  fullJacobianDividedCommRing
  fullJacobianDividedAlgebra
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Group counit of the same constructed saturated successor. -/
def successorCounit : Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π →ₐ[A] A :=
  counit (A := A) (Chain.step F k (AlgebraicClosure k) hk π hker hπ
    (GroupAlgebra.ofRing B)).carrier

/-- Group compatibility derives equality on every old integral coefficient. -/
theorem successorCounit_comparison :
    (successorCounit k F hk π hker hπ (B := B)).comp
      (AffineDilatation.comparison A F B π (Dilatation.generators (A := A) B k (AlgebraicClosure k))) =
      counit (A := A) B :=
  Chain.stepMap_counit F k (AlgebraicClosure k) hk π hker hπ (GroupAlgebra.ofRing B)

include hε in
/-- The already-derived old minor unit is retained at the successor. -/
theorem successorMinorUnit :
    IsUnit (successorCounit k F hk π hker hπ (B := B)
      (AffineDilatation.comparison A F B π (Dilatation.generators (A := A) B k (AlgebraicClosure k))
        (quotientMap G a (minorImage G a c)))) := by
  rw [← AlgHom.comp_apply, successorCounit_comparison]
  exact hε

/-- The successor counit extends to the same old-minor successor open. -/
def successorOpenPoint : LocalizedSuccessor G a c k F π →ₐ[A] A :=
  DilatationLocalization.awayPoint A _ _ _ (successorCounit k F hk π hker hπ (B := B))
    (successorMinorUnit G a c k F hk π hker hπ hε)

theorem successorOpenPoint_coefficient (x : Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) :
    successorOpenPoint G a c k F hk π hker hπ hε (algebraMap _ _ x) =
      successorCounit k F hk π hker hπ (B := B) x :=
  DilatationLocalization.awayPoint_apply A _ _ _ _ _ x

/-- All chart coefficients have their retained old integral counit. -/
theorem successorOpenPoint_comp_comparison :
    (successorOpenPoint G a c k F hk π hker hπ hε).comp
      ((dividedEquiv G a c k F π hπ).toAlgHom.comp
        (AffineDilatation.comparison A F (Initial G a c) π
          (fun i => comparison G a c (centerGenerators G a c k i)))) =
      localizedAugmentation G a c (counit (A := A) B) hε := by
  apply IsLocalization.algHom_ext (Submonoid.powers (quotientMap G a (minorImage G a c)))
  apply AlgHom.ext
  intro x
  change successorOpenPoint G a c k F hk π hker hπ hε
    (dividedEquiv G a c k F π hπ
      (AffineDilatation.comparison A F (Initial G a c) π _
        (algebraMap B (Initial G a c) x))) = _
  rw [dividedEquiv_coefficient, successorOpenPoint_coefficient,
    ← AlgHom.comp_apply, successorCounit_comparison]
  change counit (A := A) B x = localizedAugmentation G a c (counit (A := A) B) hε
    (algebraMap B (Initial G a c) x)
  rw [localizedAugmentation_apply]

/-- The divided ambient comparison preserves the chart point on all old coordinates. -/
theorem successorDividedPoint_coefficient :
    ((successorOpenPoint G a c k F hk π hker hπ hε).comp
      (dividedSuccessorComparison G a c k F π hπ)).comp
      (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k)) =
        chartCounit G a c hε := by
  rw [dividedSuccessorComparison, AlgHom.comp_assoc, AlgHom.comp_assoc,
    dividedComparison_comparison]
  change _ = (localizedAugmentation G a c (counit (A := A) B) hε).comp (comparison G a c)
  rw [dividedCoefficient]
  simpa only [AlgHom.comp_assoc] using congrArg (fun f => f.comp (comparison G a c))
    (successorOpenPoint_comp_comparison G a c k F hk π hker hπ hε)


/-- Point induced by the divided comparison into the same successor. -/
def dividedPoint : DividedAmbient G a c k F π →ₐ[A] A :=
  (successorOpenPoint G a c k F hk π hker hπ hε).comp
    (dividedSuccessorComparison G a c k F π hπ)

theorem dividedPoint_coefficient (x : Ambient G a c) :
    dividedPoint G a c k F hk π hker hπ hε
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x) = chartCounit G a c hε x :=
  AlgHom.congr_fun (successorDividedPoint_coefficient G a c k F hk π hker hπ hε) x

/-- Unit values at u are derived from the retained chart counit. -/
theorem dividedUUnit (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u)) :
    IsUnit (dividedPoint G a c k F hk π hker hπ hε
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)) := by
  rw [dividedPoint_coefficient]
  exact hu

def SuccessorUOpen (u : Ambient G a c) := Localization.Away
  (dividedSuccessorComparison G a c k F π hπ
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))

def successorUOpenRing (u : Ambient G a c) :
    CommRing (SuccessorUOpen G a c k F π hπ u) := by
  unfold SuccessorUOpen
  infer_instance

attribute [local instance] successorUOpenRing

def successorUOpenAlgebra (u : Ambient G a c) :
    Algebra A (SuccessorUOpen G a c k F π hπ u) :=
  inferInstanceAs (Algebra A (Localization.Away
    (dividedSuccessorComparison G a c k F π hπ
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))))

attribute [local instance] successorUOpenRing successorUOpenAlgebra

def successorUComparison (u : Ambient G a c) :
    Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u) →ₐ[A]
      SuccessorUOpen G a c k F π hπ u :=
  AugmentedLocalizationComparison.comparison (dividedSuccessorComparison G a c k F π hπ) _

def dividedUPoint (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u)) :
    Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u) →ₐ[A] A :=
  AugmentedLocalizationComparison.localizedCounit (dividedPoint G a c k F hk π hker hπ hε) _
    (dividedUUnit G a c k F hk π hker hπ hε u hu)

def successorUPoint (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u)) :
    SuccessorUOpen G a c k F π hπ u →ₐ[A] A :=
  AugmentedLocalizationComparison.targetPoint (dividedSuccessorComparison G a c k F π hπ)
    (dividedPoint G a c k F hk π hker hπ hε)
    (successorOpenPoint G a c k F hk π hker hπ hε) rfl _
    (dividedUUnit G a c k F hk π hker hπ hε u hu)

theorem successorUPoint_square (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u)) :
    (successorUPoint G a c k F hk π hker hπ hε u hu).comp
      (successorUComparison G a c k F π hπ u) = dividedUPoint G a c k F hk π hker hπ hε u hu :=
  AugmentedLocalizationComparison.point_square _ _ _ rfl _ _

/-- All coordinates of E[1/u] retain the integral point. -/
theorem dividedUPoint_localizedCoefficient (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) :
    (dividedUPoint G a c k F hk π hker hπ hε u hu).comp
      (DilatationLocalization.localizedCoefficient A F (Ambient G a c) π (centerGenerators G a c k)
        u (CoordinateAmbient G a c u)) = neighborhoodCounit G a c hε u hu := by
  apply IsLocalization.algHom_ext (Submonoid.powers u)
  apply AlgHom.ext
  intro x
  change dividedUPoint G a c k F hk π hker hπ hε u hu
    (DilatationLocalization.localizedCoefficient A F (Ambient G a c) π (centerGenerators G a c k)
      u (CoordinateAmbient G a c u) (algebraMap _ _ x)) = _
  rw [DilatationLocalization.localizedCoefficient_apply]
  change DilatationLocalization.awayPoint A (DividedAmbient G a c k F π) _ _ _ _
    (algebraMap (DividedAmbient G a c k F π) _
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x)) =
    neighborhoodCounit G a c hε u hu (algebraMap (Ambient G a c) _ x)
  rw [DilatationLocalization.awayPoint_apply, dividedPoint_coefficient, neighborhoodCounit_apply]

theorem dividedVUnit (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    IsUnit (dividedUPoint G a c k F hk π hker hπ hε u hu
      (dividedFinalDenominator G a c k F π hπ u v)) := by
  rw [dividedFinalDenominator_eq]
  change IsUnit (((dividedUPoint G a c k F hk π hker hπ hε u hu).comp
    (DilatationLocalization.localizedCoefficient A F (Ambient G a c) π (centerGenerators G a c k)
      u (CoordinateAmbient G a c u))) v)
  rw [dividedUPoint_localizedCoefficient]
  exact hv

def SuccessorFinalOpen (u : Ambient G a c) (v : CoordinateAmbient G a c u) :=
  Localization.Away (successorUComparison G a c k F π hπ u
    (dividedFinalDenominator G a c k F π hπ u v))

def successorFinalOpenRing (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    CommRing (SuccessorFinalOpen G a c k F π hπ u v) := by
  unfold SuccessorFinalOpen
  infer_instance

attribute [local instance] successorFinalOpenRing

def successorFinalOpenAlgebra (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    Algebra A (SuccessorFinalOpen G a c k F π hπ u v) :=
  inferInstanceAs (Algebra A (Localization.Away
    (successorUComparison G a c k F π hπ u (dividedFinalDenominator G a c k F π hπ u v))))

attribute [local instance] successorFinalOpenRing successorFinalOpenAlgebra

def successorFinalComparison (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    FullDividedFinal G a c k F π hπ u v →ₐ[A] SuccessorFinalOpen G a c k F π hπ u v :=
  AugmentedLocalizationComparison.comparison (successorUComparison G a c k F π hπ u) _

def dividedFinalPoint (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    FullDividedFinal G a c k F π hπ u v →ₐ[A] A :=
  AugmentedLocalizationComparison.localizedCounit (dividedUPoint G a c k F hk π hker hπ hε u hu) _
    (dividedVUnit G a c k F hk π hker hπ hε u hu v hv)

def successorFinalPoint (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    SuccessorFinalOpen G a c k F π hπ u v →ₐ[A] A :=
  AugmentedLocalizationComparison.targetPoint (successorUComparison G a c k F π hπ u)
    (dividedUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint_square G a c k F hk π hker hπ hε u hu) _
    (dividedVUnit G a c k F hk π hker hπ hε u hu v hv)

theorem successorFinalPoint_square (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    (successorFinalPoint G a c k F hk π hker hπ hε u hu v hv).comp
      (successorFinalComparison G a c k F π hπ u v) = dividedFinalPoint G a c k F hk π hker hπ hε u hu v hv :=
  AugmentedLocalizationComparison.point_square _ _ _ _ _ _

/-- The successor point agrees with selected saturation on the entire
final divided ambient, by coefficient equality and integral cancellation. -/
theorem dividedFinalPoint_selected (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : IsUnit (neighborhoodCounit G a c hε u hu v))
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hv
      (selectedFinalEquations G a c k u v j i) = π * z) :
    (dividedFinalPoint G a c k F hk π hker hπ hε u hu v hv).comp
      (selectedFinalEquiv G a c k F π hπ u v j he).toAlgHom =
      AdaptedMinorLocalization.saturatedCounit A F _ π (selectedFinalEquations G a c k u v j)
        (adaptedCounit G a c hε u hu v hv) hdiv := by
  apply AffineDilatation.hom_ext A F (Localization.Away v) π (selectedFinalEquations G a c k u v j) hπ
  apply IsLocalization.algHom_ext (Submonoid.powers v)
  apply IsLocalization.algHom_ext (Submonoid.powers u)
  apply AlgHom.ext
  intro x
  change dividedFinalPoint G a c k F hk π hker hπ hε u hu v hv
    (selectedFinalEquiv G a c k F π hπ u v j he
      (AffineDilatation.comparison A F _ π (selectedFinalEquations G a c k u v j)
        (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x)))) = _
  rw [selectedFinalEquiv_coefficient, fullFinalEquiv_coefficient]
  change DilatationLocalization.awayPoint A _ _ _ _ _ (algebraMap _ _ _) = _
  rw [DilatationLocalization.awayPoint_apply]
  change DilatationLocalization.awayPoint A _ _ _ _ _ (algebraMap _ _ _) = _
  rw [DilatationLocalization.awayPoint_apply, dividedPoint_coefficient]
  simp only [AlgHom.comp_apply]
  rw [AdaptedMinorLocalization.saturatedCounit_coefficient]
  exact (adaptedCounit_coordinate G a c hε u hu v hv x).symm

/-- Raw coefficients enter the same recursive successor through the
proved full/selected saturated comparison. No new map is supplied. -/
def successorRawMap (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) :
    AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j) →ₐ[A]
      SuccessorFinalOpen G a c k F π hπ u v :=
  (successorFinalComparison G a c k F π hπ u v).comp
    ((selectedFinalEquiv G a c k F π hπ u v j he).toAlgHom.comp
      (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j)))

/-- The real successor counit fixes ALL raw divided coordinates, not merely the
old coefficients. Cancellation occurs only in the integral point target A. -/
theorem successorRawPoint_square (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : IsUnit (neighborhoodCounit G a c hε u hu v))
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hv
      (selectedFinalEquations G a c k u v j i) = π * z) :
    (successorFinalPoint G a c k F hk π hker hπ hε u hu v hv).comp
      (successorRawMap G a c k F π hπ u v j he) =
      AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
        (adaptedCounit G a c hε u hu v hv) hdiv := by
  rw [successorRawMap, ← AlgHom.comp_assoc, successorFinalPoint_square,
    ← AlgHom.comp_assoc, dividedFinalPoint_selected G a c k F hk π hker hπ hε u hu v hv j he hdiv]
  apply AlgHom.ext
  intro x
  exact AdaptedMinorLocalization.saturatedCounit_saturation A F _ π
    (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hv) hdiv x

/-- Successor identity comparison on same full-minor witnesses. All
point and differential laws are constructed from the recursive group counit. -/
def AdaptedSuccessorNeighborhood : Prop :=
  AdaptedAugmentedFullNeighborhood G a c k F hε hk π hπ ∧
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ _hv : localCoordinates G a c k u v = 1,
    ∃ hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
    ∃ hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
        (selectedFinalEquations G a c k u v j i) = π * z,
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    ∃ cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
        (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))),
      ∃ hfull : IsUnit (εraw (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull))),
        ∃ he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
          AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j),
        letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenRing G a c k F π hπ u v j he cfull
        letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
        let f := successorRawMap G a c k F π hπ u v j he
        let εT := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
        let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
        let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A]
            FullJacobianOpen G a c k F π hπ u v j he cfull :=
          fullJacobianEquiv G a c k F π hπ u v j he cfull
        @CompleteJacobianChart.SuccessorConclusion A _
          (SuccessorFinalOpen G a c k F π hπ u v)
          (FullJacobianOpen G a c k F π hπ u v j he cfull)
          _ _ (successorFinalOpenRing G a c k F π hπ u v)
          (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
          _ (successorFinalOpenAlgebra G a c k F π hπ u v)
          (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
          _ _ _ _ P cfull εraw hfull f εT hf efull

theorem adaptedSuccessorNeighborhood_of_augmented
    (h : AdaptedAugmentedFullNeighborhood G a c k F hε hk π hπ) :
    AdaptedSuccessorNeighborhood G a c k F hk π hker hπ hε := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, haug⟩ := h.2
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A]
      FullJacobianOpen G a c k F π hπ u v j he cfull :=
    fullJacobianEquiv G a c k F π hπ u v j he cfull
  exact ⟨h, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    @CompleteJacobianChart.successorConclusion A _
      (SuccessorFinalOpen G a c k F π hπ u v)
      (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ (successorFinalOpenRing G a c k F π hπ u v)
      (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
      _ (successorFinalOpenAlgebra G a c k F π hπ u v)
      (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
      _ _ _ _ P cfull _ hfull
      (successorRawMap G a c k F π hπ u v j he)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
      (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
      efull⟩

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every recursive stage derives successor counit compatibility
on same full divided identity neighborhoods and their cotangent maps. -/
theorem geometricDilatationStage_adaptedSuccessor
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
        Center.AdaptedSuccessorNeighborhood G a c κ F D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε := by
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
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedAugmentedFull D m
  exact ⟨r, a, c, hε, Center.adaptedSuccessorNeighborhood_of_augmented G a c κ F
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε h⟩

/-- Literal recursive stage group counits agree on every successor-map coordinate. -/
theorem geometricDilatationStage_successorMap_counit
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    (counit (A := A) (L.geometricDilatationStage D (m + 1)).carrier).comp
      (L.geometricDilatationStage_successorMap D m) =
      counit (A := A) (L.geometricDilatationStage D m).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Chain.stepMap_counit F κ (AlgebraicClosure κ) D.reduction_surjective D.uniformizer
    D.reduction_kernel D.uniformizer_irreducible.ne_zero (L.geometricDilatationStage D m)

/-- The constructed successor point uses the group counit of the same
recursive m+1 stage, including its scalar and group structure. -/
theorem geometricDilatationStage_successorCounit
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Center.successorCounit κ F D.reduction_surjective D.uniformizer D.reduction_kernel
      D.uniformizer_irreducible.ne_zero (B := (L.geometricDilatationStage D m).carrier) =
      counit (A := A) (L.geometricDilatationStage D (m + 1)).carrier := by
  rfl

end LocalDensityMass.BasedLattice
