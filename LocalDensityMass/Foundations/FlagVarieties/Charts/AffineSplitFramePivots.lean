import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineGraphCrossChart
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineSplitFramePivots

/-! Affine split-frame pivot cover for every rank and basis. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]


variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
open SubspaceGraphChart

open Module
variable (b : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
  K (L.quotientFieldBorelLineIndex D m hm K → K))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K) R)
  (e : M ≅ graphSheaf (I := Fin (Module.finrank K W)) R)
  (r : carrierSheaf (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K) R ⟶ M)
  (hr : i ≫ r = 𝟙 M)

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
def quotientFieldAffineFrameCoefficients : ((Fin (Module.finrank K W)) → R) →ₗ[R] (R ⊗[K] (L.quotientFieldBorelLineIndex D m hm K → K)) :=
  affineFrameCoefficients R M i e

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrameCoefficients_map :
    (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (affineFrameCoefficients R M i e)) =
      e.inv ≫ i :=
  affineFrameCoefficients_map R M i e

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
def quotientFieldAffineFrameMatrix : Matrix ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) (Fin (Module.finrank K W)) R :=
  affineFrameMatrix R b M i e

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
def quotientFieldAffineFrameRetraction : (R ⊗[K] (L.quotientFieldBorelLineIndex D m hm K → K)) →ₗ[R] ((Fin (Module.finrank K W)) → R) :=
  affineFrameRetraction R M e r

include hr in
/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrame_left_inverse :
    (affineFrameRetraction R M e r).comp (affineFrameCoefficients R M i e) = LinearMap.id :=
  affineFrame_left_inverse R M i e r hr

include hr in
/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrameMatrix_left_inverse :
    LinearMap.toMatrix (b.baseChange R) (Pi.basisFun R (Fin (Module.finrank K W))) (affineFrameRetraction R M e r) *
      affineFrameMatrix R b M i e = 1 :=
  affineFrameMatrix_left_inverse R b M i e r hr

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
def quotientFieldAffineFramePivotMatrix (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) R :=
  affineFramePivotMatrix R b M i e σ

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrame_pivot_factor (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    i ≫ graphSheafRetraction (permutationBasis b σ) R = e.hom ≫
      (tilde.functor (CommRingCat.of R)).map
        (ModuleCat.ofHom (affineFramePivotMatrix R b M i e σ).toLin') :=
  affineFrame_pivot_factor R b M i e σ

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
def quotientFieldAffineFrameMinor (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) : R :=
  affineFrameMinor R b M i e σ

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrame_test_pivot (a : R →ₐ[K] S) (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))))
    (h : IsUnit ((affineFramePivotMatrix R b M i e σ).map a).det) :
    IsIso (affineFamilyTestInclusion (AffineEtaleReduction.affineMap a) M i ≫
      graphSheafRetraction (permutationBasis b σ) S) :=
  affineFrame_test_pivot R b M i e a σ h

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrame_local_pivot (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    IsIso (affineFamilyTestInclusion
      (RepresentationProjectiveCharts.localizationInclusion (k := K) (affineFrameMinor R b M i e σ)) M i ≫
      graphSheafRetraction (permutationBasis b σ) (Localization.Away (affineFrameMinor R b M i e σ))) :=
  affineFrame_local_pivot R b M i e σ

include hr in
/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrameMinorIdeal_eq_top :
    Ideal.span (Set.range (affineFrameMinor R b M i e)) = ⊤ :=
  affineFrameMinorIdeal_eq_top R b M i e r hr

include hr in
/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrameInclusion_cover (x : Spec (CommRingCat.of R)) :
    ∃ (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))))
      (y : (AffineEtaleReduction.affine (A := K) (Localization.Away (affineFrameMinor R b M i e σ))).left),
      (RepresentationProjectiveCharts.localizationInclusion (k := K) (affineFrameMinor R b M i e σ)).left y = x :=
  affineFrameInclusion_cover R b M i e r hr x

include hr in
/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
def quotientFieldAffineFrameOpenCover : (Spec (CommRingCat.of R)).OpenCover :=
  affineFrameOpenCover R b M i e r hr

/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrame_local_classification (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    ∃! q : NaiveOrthogonal.affineTest (A := K) (Localization.Away (affineFrameMinor R b M i e σ)) ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
      AffineUniversalPresentation (Localization.Away (affineFrameMinor R b M i e σ))
        (permutationBasis b σ)
        ((Scheme.Modules.pullback (RepresentationProjectiveCharts.localizationInclusion
          (k := K) (affineFrameMinor R b M i e σ)).left).obj M)
        (affineFamilyTestInclusion (RepresentationProjectiveCharts.localizationInclusion
          (k := K) (affineFrameMinor R b M i e σ)) M i) q :=
  affineFrame_local_classification R b M i e σ

include hr in
/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrameOpenCover_finite : Finite (affineFrameOpenCover R b M i e r hr).I₀ :=
  affineFrameOpenCover_finite R b M i e r hr

include hr in
/-- Same every W/ranks/all bases, EXPLICIT frame and splitting. -/
theorem quotientFieldAffineFrame_cover_classification (x : Spec (CommRingCat.of R)) :
    ∃ (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))))
      (y : (AffineEtaleReduction.affine (A := K) (Localization.Away (affineFrameMinor R b M i e σ))).left),
      (RepresentationProjectiveCharts.localizationInclusion (k := K) (affineFrameMinor R b M i e σ)).left y = x ∧
      ∃! q : NaiveOrthogonal.affineTest (A := K) (Localization.Away (affineFrameMinor R b M i e σ)) ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
        AffineUniversalPresentation (Localization.Away (affineFrameMinor R b M i e σ))
          (permutationBasis b σ)
          ((Scheme.Modules.pullback (RepresentationProjectiveCharts.localizationInclusion
            (k := K) (affineFrameMinor R b M i e σ)).left).obj M)
          (affineFamilyTestInclusion (RepresentationProjectiveCharts.localizationInclusion
            (k := K) (affineFrameMinor R b M i e σ)) M i) q :=
  affineFrame_cover_classification R b M i e r hr x

end LocalDensityMass.BasedLattice
