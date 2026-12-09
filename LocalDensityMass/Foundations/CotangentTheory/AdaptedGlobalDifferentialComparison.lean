import LocalDensityMass.Geometry.Smoothening.AdaptedGlobalSuccessorCotangent

noncomputable section
open TensorProduct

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

/-- The global map uses the same recursive successor coefficient and counit. -/
def successorGlobalDifferential : IdentityDifferential.Module B (counit (A := A) B) →ₗ[A]
    IdentityDifferential.Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B)) :=
  IdentityDifferential.map B (counit (A := A) B) _
    (AffineDilatation.comparison A F B π (Dilatation.generators (A := A) B k (AlgebraicClosure k)))
    (successorCounit_comparison k F hk π hker hπ)

theorem successorGlobalDifferential_d (x : B) :
    successorGlobalDifferential k F hk π hker hπ
      (IdentityDifferential.d B (counit (A := A) B) x) =
    IdentityDifferential.d _ (successorCounit k F hk π hker hπ (B := B))
      (AffineDilatation.comparison A F B π (Dilatation.generators (A := A) B k (AlgebraicClosure k)) x) :=
  IdentityDifferential.map_d _ _ _ _ _ x

/-- Removing the predecessor and successor old-minor opens preserves the
step differential on the entire identity module. -/
theorem originalSuccessorDifferential_square :
    (successorOpenCotangentEquiv G a c k F hk π hker hπ hε).toLinearMap.comp
      (IdentityDifferential.map (Initial G a c) (localizedAugmentation G a c (counit (A := A) B) hε)
        (successorOpenPoint G a c k F hk π hker hπ hε)
        ((dividedEquiv G a c k F π hπ).toAlgHom.comp
          (AffineDilatation.comparison A F (Initial G a c) π
            (fun i => comparison G a c (centerGenerators G a c k i))))
        (successorOpenPoint_comp_comparison G a c k F hk π hker hπ hε)) =
    (successorGlobalDifferential k F hk π hker hπ).comp
      (originalCotangentEquiv G a c (counit (A := A) B) hε).toLinearMap := by
  let e := originalCotangentEquiv G a c (counit (A := A) B) hε
  apply (LinearMap.cancel_right e.symm.surjective).mp
  apply IdentityDifferential.linearMap_ext B (counit (A := A) B)
  intro b
  have hd : e.symm (IdentityDifferential.d B (counit (A := A) B) b) =
      IdentityDifferential.d (Initial G a c) (localizedAugmentation G a c (counit (A := A) B) hε)
        (algebraMap B (Initial G a c) b) :=
    e.symm_apply_eq.mpr (originalCotangentEquiv_d G a c (counit (A := A) B) hε b).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hd, IdentityDifferential.map_d]
  change successorOpenCotangentEquiv G a c k F hk π hker hπ hε
    (IdentityDifferential.d _ _ (dividedEquiv G a c k F π hπ
      (AffineDilatation.comparison A F (Initial G a c) π _
        (algebraMap B (Initial G a c) b)))) = _
  rw [dividedEquiv_coefficient, successorOpenCotangentEquiv_d]
  rw [originalCotangentEquiv_d, successorGlobalDifferential_d]


/-- ALL twice-localized successor differentials retain the old-minor identity
coordinates, including coefficients that are not global polynomial images. -/
theorem successorFinalCotangentEquiv_twice_d (hu : IsUnit (chartCounit G a c hε u))
    (hv : IsUnit (neighborhoodCounit G a c hε u hu v)) (x : LocalizedSuccessor G a c k F π) :
    successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hv
      (IdentityDifferential.d _ (successorFinalPoint G a c k F hk π hker hπ hε u hu v hv)
        (algebraMap _ (SuccessorFinalOpen G a c k F π hπ u v)
          (algebraMap _ (SuccessorUOpen G a c k F π hπ u) x))) =
    successorOpenCotangentEquiv G a c k F hk π hker hπ hε
      (IdentityDifferential.d _ (successorOpenPoint G a c k F hk π hker hπ hε) x) := by
  simp only [successorFinalCotangentEquiv, LinearEquiv.trans_apply, successorUCotangentEquiv]
  have hV := AugmentedLocalizationComparison.targetCotangentEquiv_d
    (successorUComparison G a c k F π hπ u)
    (dividedUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint G a c k F hk π hker hπ hε u hu)
    (successorUPoint_square G a c k F hk π hker hπ hε u hu)
    (dividedFinalDenominator G a c k F π hπ u v)
    (dividedVUnit G a c k F hk π hker hπ hε u hu v hv)
    (algebraMap _ (SuccessorUOpen G a c k F π hπ u) x)
  have hU := AugmentedLocalizationComparison.targetCotangentEquiv_d
    (dividedSuccessorComparison G a c k F π hπ)
    (dividedPoint G a c k F hk π hker hπ hε)
    (successorOpenPoint G a c k F hk π hker hπ hε) rfl
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)
    (dividedUUnit G a c k F hk π hker hπ hε u hu) x
  exact (congrArg (fun z => successorOpenCotangentEquiv G a c k F hk π hker hπ hε
    (successorUCotangentEquiv G a c k F hk π hker hπ hε u hu z)) hV).trans
      (congrArg (successorOpenCotangentEquiv G a c k F hk π hker hπ hε) hU)

omit [Fintype k] in
/-- Both target coefficient localizations commute on all divided
coefficients, with their canonical scalar maps. -/
theorem successorFinalComparison_twice_coefficient (z : DividedAmbient G a c k F π) :
    successorFinalComparison G a c k F π hπ u v
      (algebraMap _ (FullDividedFinal G a c k F π hπ u v)
        (algebraMap _ (Localization.Away
          (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)) z)) =
    algebraMap _ (SuccessorFinalOpen G a c k F π hπ u v)
      (algebraMap _ (SuccessorUOpen G a c k F π hπ u)
        (dividedSuccessorComparison G a c k F π hπ z)) := by
  have hV := AugmentedLocalizationComparison.comparison_coefficient
    (successorUComparison G a c k F π hπ u) (dividedFinalDenominator G a c k F π hπ u v)
    (algebraMap _ (Localization.Away
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)) z)
  have hU := AugmentedLocalizationComparison.comparison_coefficient
    (dividedSuccessorComparison G a c k F π hπ)
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u) z
  exact hV.trans (congrArg (algebraMap _ (SuccessorFinalOpen G a c k F π hπ u v)) hU)

/-- The integral smooth-chart differential and the global recursive successor
map commute before the final u/v/full-minor localization. -/
theorem ambientSuccessorDifferential_square :
    (successorOpenCotangentEquiv G a c k F hk π hker hπ hε).toLinearMap.comp
      ((IdentityDifferential.map (DividedAmbient G a c k F π)
        (dividedPoint G a c k F hk π hker hπ hε)
        (successorOpenPoint G a c k F hk π hker hπ hε)
        (dividedSuccessorComparison G a c k F π hπ) rfl).comp
      (IdentityDifferential.map (Ambient G a c) (chartCounit G a c hε)
        (dividedPoint G a c k F hk π hker hπ hε)
        (AffineDilatation.comparison A F _ π (centerGenerators G a c k))
        (successorDividedPoint_coefficient G a c k F hk π hker hπ hε))) =
    (successorGlobalDifferential k F hk π hker hπ).comp
      (chartDifferential G a c (counit (A := A) B) hε) := by
  apply IdentityDifferential.linearMap_ext
  intro x
  have h := DFunLike.congr_fun (originalSuccessorDifferential_square G a c k F hk π hker hπ hε)
    (IdentityDifferential.d (Initial G a c) (localizedAugmentation G a c (counit (A := A) B) hε)
      (comparison G a c x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, IdentityDifferential.map_d] at h
  let D₀ : IdentityDifferential.Module (Ambient G a c) (chartCounit G a c hε) →ₗ[A]
      IdentityDifferential.Module (DividedAmbient G a c k F π) (dividedPoint G a c k F hk π hker hπ hε) :=
    IdentityDifferential.map (Ambient G a c) (chartCounit G a c hε)
      (dividedPoint G a c k F hk π hker hπ hε)
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k))
      (successorDividedPoint_coefficient G a c k F hk π hker hπ hε)
  let D₁ : IdentityDifferential.Module (DividedAmbient G a c k F π) (dividedPoint G a c k F hk π hker hπ hε) →ₗ[A]
      IdentityDifferential.Module (LocalizedSuccessor G a c k F π) (successorOpenPoint G a c k F hk π hker hπ hε) :=
    IdentityDifferential.map (DividedAmbient G a c k F π) (dividedPoint G a c k F hk π hker hπ hε)
      (successorOpenPoint G a c k F hk π hker hπ hε)
      (dividedSuccessorComparison G a c k F π hπ) rfl
  have h₀ : D₀ (IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x) =
      IdentityDifferential.d (DividedAmbient G a c k F π) (dividedPoint G a c k F hk π hker hπ hε)
        (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x) :=
    IdentityDifferential.map_d _ _ _ _ _ x
  have h₁ : D₁ (IdentityDifferential.d (DividedAmbient G a c k F π)
      (dividedPoint G a c k F hk π hker hπ hε)
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x)) =
      IdentityDifferential.d (LocalizedSuccessor G a c k F π) (successorOpenPoint G a c k F hk π hker hπ hε)
        (dividedSuccessorComparison G a c k F π hπ
          (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x)) :=
    IdentityDifferential.map_d _ _ _ _ _ _
  have hcoeff := AlgHom.congr_fun (dividedComparison_comparison G a c k F π) x
  change dividedComparison G a c k F π
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x) = _ at hcoeff
  have hc : dividedSuccessorComparison G a c k F π hπ
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x) =
      dividedEquiv G a c k F π hπ
        (AffineDilatation.comparison A F (Initial G a c) π
          (fun i => comparison G a c (centerGenerators G a c k i)) (comparison G a c x)) :=
    congrArg (dividedEquiv G a c k F π hπ) hcoeff
  have hleft := (congrArg (fun z => successorOpenCotangentEquiv G a c k F hk π hker hπ hε (D₁ z)) h₀).trans
    ((congrArg (successorOpenCotangentEquiv G a c k F hk π hker hπ hε) h₁).trans
      (congrArg (fun z => successorOpenCotangentEquiv G a c k F hk π hker hπ hε
        (IdentityDifferential.d (LocalizedSuccessor G a c k F π)
          (successorOpenPoint G a c k F hk π hker hπ hε) z)) hc))
  have hchart : chartDifferential G a c (counit (A := A) B) hε
      (IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x) =
      originalCotangentEquiv G a c (counit (A := A) B) hε
        (IdentityDifferential.d (Initial G a c) (localizedAugmentation G a c (counit (A := A) B) hε)
          (comparison G a c x)) :=
    congrArg (originalCotangentEquiv G a c (counit (A := A) B) hε)
      (IdentityDifferential.map_d (Ambient G a c)
        ((localizedAugmentation G a c (counit (A := A) B) hε).comp (comparison G a c))
        (localizedAugmentation G a c (counit (A := A) B) hε) (comparison G a c) rfl x)
  exact hleft.trans (h.trans (congrArg (successorGlobalDifferential k F hk π hker hπ) hchart).symm)


/-- This map is literally the group step differential, not a new map
with the same target defect. -/
theorem successorGlobalDifferential_eq_step :
    successorGlobalDifferential k F hk π hker hπ (B := B) =
      Chain.stepDifferentialMap F k (AlgebraicClosure k) hk π hker hπ (GroupAlgebra.ofRing B) := by
  dsimp only [GroupAlgebra.ofRing]
  apply IdentityDifferential.linearMap_ext
  intro x
  rw [successorGlobalDifferential_d]
  exact (Chain.stepDifferentialMap_d F k (AlgebraicClosure k) hk π hker hπ
    (GroupAlgebra.ofRing B) x).symm

end LocalDensityMass.IdentityJacobianChart.Center
