import LocalDensityMass.Geometry.Smoothening.AdaptedCotangentQuotients

/-! Identify the retained successor identity quotient with the literal global
recursive successor, preserving points, coefficients and torsion lengths. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]

/-- A counit-unit localization preserves the integral point cotangent. -/
def awayPointCotangentEquiv (ε : R →ₐ[A] A) (d : R) (hd : IsUnit (ε d)) :
    Module (Localization.Away d) (DilatationLocalization.awayPoint A R d _ ε hd) ≃ₗ[A]
      Module R ε := by
  letI : Algebra.FormallyEtale R (Localization.Away d) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers d)
  exact etaleCotangentEquiv R ε _ (by
    apply AlgHom.ext
    intro x
    exact DilatationLocalization.awayPoint_apply A R d _ ε hd x)

theorem awayPointCotangentEquiv_d (ε : R →ₐ[A] A) (d : R) (hd : IsUnit (ε d)) (x : R) :
    awayPointCotangentEquiv ε d hd
      (IdentityDifferential.d _ (DilatationLocalization.awayPoint A R d _ ε hd)
        (algebraMap R (Localization.Away d) x)) = IdentityDifferential.d R ε x := by
  letI : Algebra.FormallyEtale R (Localization.Away d) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers d)
  exact etaleCotangentEquiv_d R ε _ _ x
end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.IdentityRelationQuotient
variable {A M N T : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup T] [Module A M] [Module A N] [Module A T]
/-- A target equivalence preserves the entire quotient and classes. -/
theorem conclusion_targetEquiv {Z : Type*} (f : M →ₗ[A] N) (X : Set Z) (v : Z → M)
    (e : N ≃ₗ[A] T) (h : Conclusion f X v) : Conclusion (e.toLinearMap.comp f) X v := by
  intro I b
  obtain ⟨q, hq, _⟩ := h I b
  refine ⟨q.trans e, ?_, torsion_length_eq (q.trans e)⟩
  intro x
  exact congrArg e (hq x)
end LocalDensityMass.IdentityRelationQuotient

namespace LocalDensityMass.CompleteJacobianChart
open AffineEtaleReduction
universe u
variable {A R T S U M : Type u} [CommRing A] [CommRing R] [CommRing T] [CommRing S]
  [Algebra A R] [Algebra A T] [Algebra A S] [AddCommGroup M] [Module A M]
variable {ι ρ : Type*} [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι) (ε : R →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c))))
  (f : R →ₐ[A] T) (η : T →ₐ[A] A) (hf : η.comp f = ε) (e : Open Q c ≃ₐ[A] S)
  (coeff : U → S) (X : Set U) (g : IdentityDifferential.Module T η ≃ₗ[A] M)

/-- The same coordinate quotient targets the module through its given equivalence. -/
def TargetQuotientConclusion : Prop :=
  IdentityRelationQuotient.Conclusion (g.toLinearMap.comp (successorDifferential Q c ε hε f η hf e)) X
    (fun z => IdentityDifferential.d S (transportedCounit Q c ε hε e) (coeff z))

/-- This comparison retains the entire target-quotient conclusion definitionally. -/
theorem targetQuotientConclusion_iff : TargetQuotientConclusion Q c ε hε f η hf e coeff X g ↔
    IdentityRelationQuotient.Conclusion (g.toLinearMap.comp (successorDifferential Q c ε hε f η hf e)) X
      (fun z => IdentityDifferential.d S (transportedCounit Q c ε hε e) (coeff z)) := Iff.rfl

/-- The quotient and target equivalence derive all class and length equations. -/
theorem targetQuotientConclusion (h : QuotientConclusion Q c ε hε f η hf e coeff X) :
    TargetQuotientConclusion Q c ε hε f η hf e coeff X g :=
  IdentityRelationQuotient.conclusion_targetEquiv _ _ _ g h

end LocalDensityMass.CompleteJacobianChart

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
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

variable (u : Ambient G a c) (v : CoordinateAmbient G a c u)
  {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
  (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
    AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
  (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
    (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))))

attribute [local instance] successorUOpenRing successorUOpenAlgebra
  successorFinalOpenRing successorFinalOpenAlgebra


/-- Canonical target coefficient algebra for the first successor localization. -/
def successorUBaseAlgebra : Algebra (LocalizedSuccessor G a c k F π)
    (SuccessorUOpen G a c k F π hπ u) :=
  inferInstanceAs (Algebra (LocalizedSuccessor G a c k F π)
    (Localization.Away (dividedSuccessorComparison G a c k F π hπ
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))))

/-- Canonical target coefficient algebra for the second successor localization. -/
def successorFinalBaseAlgebra : Algebra (SuccessorUOpen G a c k F π hπ u)
    (SuccessorFinalOpen G a c k F π hπ u v) :=
  inferInstanceAs (Algebra (SuccessorUOpen G a c k F π hπ u)
    (Localization.Away (successorUComparison G a c k F π hπ u
      (dividedFinalDenominator G a c k F π hπ u v))))

attribute [local instance] successorUBaseAlgebra successorFinalBaseAlgebra

/-- The old-minor target cotangent is the same global successor counit module. -/
def successorOpenCotangentEquiv :
    IdentityDifferential.Module (LocalizedSuccessor G a c k F π)
      (successorOpenPoint G a c k F hk π hker hπ hε) ≃ₗ[A]
    IdentityDifferential.Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B)) :=
  IdentityDifferential.awayPointCotangentEquiv _ _
    (successorMinorUnit G a c k F hk π hker hπ hε)

theorem successorOpenCotangentEquiv_d
    (x : Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) :
    successorOpenCotangentEquiv G a c k F hk π hker hπ hε
      (IdentityDifferential.d _ (successorOpenPoint G a c k F hk π hker hπ hε)
        (algebraMap _ (LocalizedSuccessor G a c k F π) x)) =
      IdentityDifferential.d _ (successorCounit k F hk π hker hπ (B := B)) x :=
  IdentityDifferential.awayPointCotangentEquiv_d _ _ _ x

/-- The first successor localization retains its counit module. -/
def successorUCotangentEquiv (hu : IsUnit (chartCounit G a c hε u)) :
    IdentityDifferential.Module (SuccessorUOpen G a c k F π hπ u)
      (successorUPoint G a c k F hk π hker hπ hε u hu) ≃ₗ[A]
    IdentityDifferential.Module (LocalizedSuccessor G a c k F π)
      (successorOpenPoint G a c k F hk π hker hπ hε) :=
  AugmentedLocalizationComparison.targetCotangentEquiv
    (dividedSuccessorComparison G a c k F π hπ)
    (dividedPoint G a c k F hk π hker hπ hε)
    (successorOpenPoint G a c k F hk π hker hπ hε) rfl _
    (dividedUUnit G a c k F hk π hker hπ hε u hu)

/-- Both final target localizations and the old minor preserve the same global
successor identity module. The opens need not be groups. -/
def successorFinalCotangentEquiv (hu : IsUnit (chartCounit G a c hε u))
    (hv : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    IdentityDifferential.Module (SuccessorFinalOpen G a c k F π hπ u v)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hv) ≃ₗ[A]
    IdentityDifferential.Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B)) :=
  ((AugmentedLocalizationComparison.targetCotangentEquiv
    (successorUComparison G a c k F π hπ u)
    (dividedUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint_square G a c k F hk π hker hπ hε u hu) _
    (dividedVUnit G a c k F hk π hker hπ hε u hu v hv)).trans
      (successorUCotangentEquiv G a c k F hk π hker hπ hε u hu)).trans
        (successorOpenCotangentEquiv G a c k F hk π hker hπ hε)

theorem successorFinalCotangentEquiv_d (hu : IsUnit (chartCounit G a c hε u))
    (hv : IsUnit (neighborhoodCounit G a c hε u hu v))
    (x : Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) :
    successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hv
      (IdentityDifferential.d _ (successorFinalPoint G a c k F hk π hker hπ hε u hu v hv)
        (algebraMap _ (SuccessorFinalOpen G a c k F π hπ u v)
          (algebraMap _ (SuccessorUOpen G a c k F π hπ u)
            (algebraMap _ (LocalizedSuccessor G a c k F π) x)))) =
      IdentityDifferential.d _ (successorCounit k F hk π hker hπ (B := B)) x := by
  simp only [successorFinalCotangentEquiv, LinearEquiv.trans_apply,
    successorUCotangentEquiv]
  have hV := AugmentedLocalizationComparison.targetCotangentEquiv_d
    (successorUComparison G a c k F π hπ u)
    (dividedUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint_square G a c k F hk π hker hπ hε u hu)
    (dividedFinalDenominator G a c k F π hπ u v)
    (dividedVUnit G a c k F hk π hker hπ hε u hu v hv)
    (algebraMap _ (SuccessorUOpen G a c k F π hπ u)
      (algebraMap _ (LocalizedSuccessor G a c k F π) x))
  have hU := AugmentedLocalizationComparison.targetCotangentEquiv_d
    (dividedSuccessorComparison G a c k F π hπ)
    (dividedPoint G a c k F hk π hker hπ hε)
    (successorOpenPoint G a c k F hk π hker hπ hε) rfl
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)
    (dividedUUnit G a c k F hk π hker hπ hε u hu)
    (algebraMap _ (LocalizedSuccessor G a c k F π) x)
  exact (congrArg (fun z => successorOpenCotangentEquiv G a c k F hk π hker hπ hε
      (successorUCotangentEquiv G a c k F hk π hker hπ hε u hu z)) hV).trans
    ((congrArg (successorOpenCotangentEquiv G a c k F hk π hker hπ hε) hU).trans
      (successorOpenCotangentEquiv_d G a c k F hk π hker hπ hε x))

/-- The target-localization equivalence identifies the global successor
TORSION length, without a decrease or torsion-freeness assumption. -/
theorem successorFinalCotangentEquiv_torsion_length (hu : IsUnit (chartCounit G a c hε u))
    (hv : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    Module.length A (Submodule.torsion A (IdentityDifferential.Module
      (SuccessorFinalOpen G a c k F π hπ u v)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hv))) =
    Module.length A (Submodule.torsion A (IdentityDifferential.Module
      (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B)))) :=
  IdentityRelationQuotient.torsion_length_eq
    (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hv)

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
variable (hπirr : Irreducible π)
  (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

/-- Coordinate quotients at the same witnesses target the global successor module. -/
def AdaptedGlobalQuotientNeighborhood : Prop :=
  AdaptedQuotientNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr ∧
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
        letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenRing G a c k F π hπ u v j he cfull
        letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
        let f := successorRawMap G a c k F π hπ u v j he
        let εT := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
        let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
        let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          fullJacobianEquiv G a c k F π hπ u v j he cfull
        (@LiteralDividedPresentation.RelationKernelConclusion A (Localization.Away v) _ _ _
          _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull
          (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull) f εT hf
          (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))
          (fun i => dividedRelationMap G a c k F π hπ u v j he cfull
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr i)) ∧
        IdentityRelationQuotient.Conclusion (oldFinalDifferential G a c hε u v hu hvunit)
          (Set.range (oldKernelGenerators G a c))
          (fun x => IdentityDifferential.d (Localization.Away v)
            (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) ∧
        @CompleteJacobianChart.TargetQuotientConclusion A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π) (IdentityDifferential.Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) (successorCounit k F hk π hker hπ (B := B)))
          _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ _ _ P cfull εraw hfull f εT hf efull
          (dividedRelationMap G a c k F π hπ u v j he cfull)
          {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))}
          (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit) ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit


/-- The same quotient witnesses now target the global successor group
cotangent, retaining every class and its torsion length. -/
theorem adaptedGlobalQuotientNeighborhood_of_quotient
    (h : AdaptedQuotientNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedGlobalQuotientNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hrows, hold, hnew, hcounit⟩ := h.2
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  have hglobal := @CompleteJacobianChart.targetQuotientConclusion A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π) (IdentityDifferential.Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) (successorCounit k F hk π hker hπ (B := B)))
    _ _ _ instS _ _ algS _ _ _ _ _ _
    (rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)) cfull
    (AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv) hfull
    (successorRawMap G a c k F π hπ u v j he)
    (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
    (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
    (fullJacobianEquiv G a c k F π hπ u v j he cfull)
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
      (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))}
    (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit) hnew
  dsimp (config := { proj := false }) only [AdaptedGlobalQuotientNeighborhood]
  with_reducible refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, ?_, ?_, ?_, ?_⟩
  · with_reducible exact hrows
  · with_reducible exact hold
  · with_reducible exact hglobal
  · with_reducible exact hcounit

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage gives the global successor quotient at same retained identity witnesses. -/
theorem geometricDilatationStage_adaptedGlobalSuccessorCotangent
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
        ∃ hr : r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
            (SmoothCenterPresentation.finiteGenerators A B.carrier).1,
          Center.AdaptedGlobalQuotientNeighborhood G a c κ F D.reduction_surjective
            D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε
            D.uniformizer_irreducible
            (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) hr := by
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedCotangentQuotients D m
  exact ⟨r, a, c, hε, hr, Center.adaptedGlobalQuotientNeighborhood_of_quotient _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The global quotient target has the m+1 defect as its torsion
length. Finiteness is inherited from the recursive group module. -/
theorem geometricDilatationStage_globalSuccessorTorsionLength
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Module.length A (Submodule.torsion A (IdentityDifferential.Module
      (Dilatation.Ring (A := A) (L.geometricDilatationStage D m).carrier F κ (AlgebraicClosure κ) D.uniformizer)
      (Center.successorCounit κ F D.reduction_surjective D.uniformizer D.reduction_kernel
        D.uniformizer_irreducible.ne_zero (B := (L.geometricDilatationStage D m).carrier)))) =
      (L.geometricDilatationStage_identityDefect D (m + 1) : ℕ∞) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (L.geometricDilatationStage_identityDefect_coe D (m + 1)).symm

end LocalDensityMass.BasedLattice
