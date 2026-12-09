import LocalDensityMass.Foundations.CotangentTheory.AdaptedGlobalDifferentialComparison
import LocalDensityMass.Foundations.CotangentTheory.AdaptedGlobalDifferentialMaps

noncomputable section
open TensorProduct

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
universe u
variable {A E S : Type u} [CommRing A] [CommRing E] [CommRing S] [Algebra A E] [Algebra A S]
variable {ι ρ : Type*} {σ : Type} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι)) (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)
variable {T : Type u} [CommRing T] [Algebra A T] {V : Type*} [AddCommGroup V] [_root_.Module A V]
variable (f : AffineDilatation.Presentation A E π g →ₐ[A] T) (ηT : T →ₐ[A] A)
  (hf : ηT.comp f = ε) (η : E →ₐ[A] A) (hη : oldCounit π g ε = η)
  (z : IdentityDifferential.Module T ηT →ₗ[A] V) (q : IdentityDifferential.Module E η →ₗ[A] V)

/-- The same whole old/full/global coefficient square, with its two maps. -/
def GlobalOldSquareConclusion : Prop :=
  (z.comp (CompleteJacobianChart.successorDifferential (presentation P.toPresentation π g)
    c ε hε f ηT hf e)).comp (oldDifferentialAt P π g c ε hε e η hη) = q

/-- The comparison is definitionally the entire equality. -/
theorem globalOldSquareConclusion_iff : GlobalOldSquareConclusion P π g c ε hε e f ηT hf η hη z q ↔
    (z.comp (CompleteJacobianChart.successorDifferential (presentation P.toPresentation π g)
      c ε hε f ηT hf e)).comp (oldDifferentialAt P π g c ε hε e η hη) = q := Iff.rfl

/-- The derived scalar square proves the same full global square. -/
theorem globalOldSquareConclusion
    (hs : z.comp (IdentityDifferential.map E η ηT
      (f.comp (AffineDilatation.baseMap A E π g))
      (oldScalarPoint_square π g ε f ηT hf η hη)) = q) :
    GlobalOldSquareConclusion P π g c ε hε e f ηT hf η hη z q :=
  successorDifferential_globalOldSquare P π g c ε hε e f ηT hf η hη z q hs

end LocalDensityMass.LiteralDividedPresentation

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



attribute [local instance] successorUBaseAlgebra successorFinalBaseAlgebra

variable (hu : IsUnit (chartCounit G a c hε u))
  (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
  (hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
    (selectedFinalEquations G a c k u v j i) = π * z)
  (hfull : IsUnit ((AdaptedMinorLocalization.rawCounit A _ π
    (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv)
    (MvPolynomial.aeval (rawPolynomialPresentation G a c u v π
      (selectedFinalEquations G a c k u v j)).val
      (LiteralDividedPresentation.bareMinor (rawPolynomialPresentation G a c u v π
        (selectedFinalEquations G a c k u v j)) cfull))))


omit [Fintype k] in
/-- All coefficients retain the successor raw coefficient map
through the selected/full equivalence and both localizations. -/
theorem successorRawOld_coefficient (x : Ambient G a c) :
    successorRawMap G a c k F π hπ u v j he
      (AffineDilatation.baseMap A (Localization.Away v) π (selectedFinalEquations G a c k u v j)
        (oldRelationMap G a c u v x)) =
    algebraMap _ (SuccessorFinalOpen G a c k F π hπ u v)
      (algebraMap _ (SuccessorUOpen G a c k F π hπ u)
        (dividedSuccessorComparison G a c k F π hπ
          (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x))) := by
  have hs := selectedFinalEquiv_coefficient G a c k F π hπ u v j he (oldRelationMap G a c u v x)
  have hf := fullFinalEquiv_coefficient G a c k F π hπ u v x
  have hc := successorFinalComparison_twice_coefficient G a c k F π hπ u v
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x)
  have h := congrArg (successorFinalComparison G a c k F π hπ u v) (hs.trans hf)
  exact h.trans hc

/-- Old coefficient differential before the full-minor chart;
its target is the retained successor u/image(v) module. -/
def oldScalarDifferential :
    IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) →ₗ[A]
    IdentityDifferential.Module (SuccessorFinalOpen G a c k F π hπ u v)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit) :=
  IdentityDifferential.map _ _ _
    ((successorRawMap G a c k F π hπ u v j he).comp
      (AffineDilatation.baseMap A (Localization.Away v) π (selectedFinalEquations G a c k u v j)))
    (LiteralDividedPresentation.oldScalarPoint_square π (selectedFinalEquations G a c k u v j)
      (AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
        (adaptedCounit G a c hε u hu v hvunit) hdiv)
      (successorRawMap G a c k F π hπ u v j he)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
      (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
      (adaptedCounit G a c hε u hu v hvunit)
      (LiteralDividedPresentation.oldCounit_raw π (selectedFinalEquations G a c k u v j)
        (adaptedCounit G a c hε u hu v hvunit) hdiv))

/-- Removing target cotangent localizations gives the entire global
old-to-new square for the raw coefficient differential. -/
def ScalarSuccessorSquareConclusion : Prop :=
    (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit).toLinearMap.comp
      (oldScalarDifferential G a c k F hk π hker hπ hε u v j he hu hvunit hdiv) =
    (successorGlobalDifferential k F hk π hker hπ).comp
      (oldFinalDifferential G a c hε u v hu hvunit)

/-- The entire raw coefficient square is derived at the integral point. -/
theorem scalarSuccessorDifferential_square :
    ScalarSuccessorSquareConclusion G a c k F hk π hker hπ hε u v j he hu hvunit hdiv := by
  dsimp (config := { proj := false }) only [ScalarSuccessorSquareConclusion]
  let eold := adaptedCotangentEquiv G a c hε u hu v hvunit
  apply (LinearMap.cancel_right eold.symm.surjective).mp
  apply IdentityDifferential.linearMap_ext (Ambient G a c) (chartCounit G a c hε)
  intro x
  have hd : eold.symm (IdentityDifferential.d _ (chartCounit G a c hε) x) =
      IdentityDifferential.d _ (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x) :=
    eold.symm_apply_eq.mpr (adaptedCotangentEquiv_d G a c hε u hu v hvunit x).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hd, oldScalarDifferential, IdentityDifferential.map_d]
  simp only [AlgHom.comp_apply]
  rw [successorRawOld_coefficient, successorFinalCotangentEquiv_twice_d, oldFinalDifferential_coordinate]
  have h := DFunLike.congr_fun (ambientSuccessorDifferential_square G a c k F hk π hker hπ hε)
    (IdentityDifferential.d _ (chartCounit G a c hε) x)
  have h₀ := IdentityDifferential.map_d (Ambient G a c) (chartCounit G a c hε)
    (dividedPoint G a c k F hk π hker hπ hε)
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k))
    (successorDividedPoint_coefficient G a c k F hk π hker hπ hε) x
  have h₁ := IdentityDifferential.map_d (DividedAmbient G a c k F π)
    (dividedPoint G a c k F hk π hker hπ hε)
    (successorOpenPoint G a c k F hk π hker hπ hε)
    (dividedSuccessorComparison G a c k F π hπ) rfl
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x)
  have hleft := (congrArg (fun z => successorOpenCotangentEquiv G a c k F hk π hker hπ hε
    ((IdentityDifferential.map (DividedAmbient G a c k F π)
      (dividedPoint G a c k F hk π hker hπ hε)
      (successorOpenPoint G a c k F hk π hker hπ hε)
      (dividedSuccessorComparison G a c k F π hπ) rfl) z)) h₀).trans
    (congrArg (successorOpenCotangentEquiv G a c k F hk π hker hπ hε) h₁)
  exact hleft.symm.trans h

/-- The complete-minor successor differential with its global target. -/
def fullGlobalDifferential :
    letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
    letI cotangentAdd : AddCommGroup (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
      @IdentityDifferential.moduleAddCommGroup A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
    letI cotangentAction : _root_.Module A (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
      @IdentityDifferential.moduleModule A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
    @IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
      (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e) →ₗ[A]
      IdentityDifferential.Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
        (successorCounit k F hk π hker hπ (B := B)) := by
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
  let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
  letI cotangentAdd : AddCommGroup (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
    @IdentityDifferential.moduleAddCommGroup A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
  letI cotangentAction : _root_.Module A (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
    @IdentityDifferential.moduleModule A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
  let f := successorRawMap G a c k F π hπ u v j he
  let η := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
  let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
  let D : (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) →ₗ[A]
      IdentityDifferential.Module (SuccessorFinalOpen G a c k F π hπ u v)
        (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit) :=
    @CompleteJacobianChart.successorDifferential A _ _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ _ instS _ _ algS _ _ _ _
      P cfull εraw hfull f η hf e
  exact (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit).toLinearMap.comp D

/-- The old coefficient differential at the retained integral point. -/
def fullOldDifferential :
    letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
    letI cotangentAdd : AddCommGroup (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
      @IdentityDifferential.moduleAddCommGroup A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
    letI cotangentAction : _root_.Module A (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
      @IdentityDifferential.moduleModule A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
    IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) →ₗ[A]
    @IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
      (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e) := by
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
  let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
  letI cotangentAdd : AddCommGroup (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
    @IdentityDifferential.moduleAddCommGroup A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
  letI cotangentAction : _root_.Module A (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)) :=
    @IdentityDifferential.moduleModule A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (@CompleteJacobianChart.transportedCounit A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e)
  exact @LiteralDividedPresentation.oldDifferentialAt A (Localization.Away v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
    _ _ instS _ algS _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
    π (selectedFinalEquations G a c k u v j) cfull εraw hfull e
    (adaptedCounit G a c hε u hu v hvunit)
    (LiteralDividedPresentation.oldCounit_raw π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv)

/-- The complete square as a compact proposition for retained witnesses. -/
def GlobalDifferentialSquareConclusion : Prop :=
    letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv
    let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      fullJacobianEquiv G a c k F π hπ u v j he cfull
    @LiteralDividedPresentation.GlobalOldSquareConclusion A (Localization.Away v)
      (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ instS _ algS _ _ _ _ _ _ _
      (finalPolynomialPresentation G a c u v) π (selectedFinalEquations G a c k u v j)
      cfull εraw hfull e _ _ _ _ _ _
      (successorRawMap G a c k F π hπ u v j he)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
      (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
      (adaptedCounit G a c hε u hu v hvunit)
      (LiteralDividedPresentation.oldCounit_raw π (selectedFinalEquations G a c k u v j)
        (adaptedCounit G a c hε u hu v hvunit) hdiv)
      (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit).toLinearMap
      ((successorGlobalDifferential k F hk π hker hπ).comp (oldFinalDifferential G a c hε u v hu hvunit))

/-- The entire matching-basis coefficient map commutes with the global
old-to-new group map at the retained integral point. -/
theorem fullJacobian_globalDifferential_square :
    GlobalDifferentialSquareConclusion G a c k F hk π hker hπ hε u v j he cfull hu hvunit hdiv hfull := by
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let εraw := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
    (adaptedCounit G a c hε u hu v hvunit) hdiv
  have hs := scalarSuccessorDifferential_square G a c k F hk π hker hπ hε
    u v j he hu hvunit hdiv
  dsimp (config := { proj := false }) only [ScalarSuccessorSquareConclusion, oldScalarDifferential] at hs
  exact @LiteralDividedPresentation.globalOldSquareConclusion A (Localization.Away v)
    (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ instS _ algS _ _ _ _ _ _ _
    (finalPolynomialPresentation G a c u v) π (selectedFinalEquations G a c k u v j)
    cfull εraw hfull (fullJacobianEquiv G a c k F π hπ u v j he cfull) _ _ _ _ _ _
    (successorRawMap G a c k F π hπ u v j he)
    (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
    (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
    (adaptedCounit G a c hε u hu v hvunit)
    (LiteralDividedPresentation.oldCounit_raw π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv)
    (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit).toLinearMap
    ((successorGlobalDifferential k F hk π hker hπ).comp (oldFinalDifferential G a c hε u v hu hvunit)) hs

end LocalDensityMass.IdentityJacobianChart.Center
