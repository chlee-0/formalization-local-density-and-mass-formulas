import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelQuotientPivotKernel
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineQuotientPivotCover

/-! Quotient pivot cover and exact source/quotient class equivalence at every rank. -/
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
variable (X Y Z : Over (NaiveOrthogonal.Base (A := K)))
  (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
  (b : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K))

variable (𝓕 𝓖 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X)

variable (M : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X)
  {Q : X.left.Modules}
  (π : nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

include b in
/-- Full quotient-frame converse under EXPLICIT whole kernel. -/
theorem quotientFieldQuotientFrames_sourceFrames
    (hk : IsLimit (KernelFork.ofι i hπ))
    (hQ : HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X Q π) :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i :=
  hasAffineQuotientFrames_sourceFrames M i π hπ hk b hQ

include b hc in
/-- Precise SOURCE class is quotient frames plus exact kernel under cokernel. -/
theorem quotientFieldSourceFrames_iff_quotientFrames_kernel :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i ↔
      HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X Q π ∧
        Nonempty (IsLimit (KernelFork.ofι i hπ)) :=
  hasAffineSplitFrames_iff_quotientFrames_kernel M i π hπ hc b

include b hc in
/-- Explicit Mono and cokernel suffice, with no frame or classifier premise. -/
theorem quotientFieldQuotientFrames_sourceFrames_of_mono [Mono i]
    (hQ : HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X Q π) :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i :=
  hasAffineQuotientFrames_sourceFrames_of_mono M i π hπ hc b hQ

include b hc in
/-- The Mono/cokernel quotient-frame class agrees with frames. -/
theorem quotientFieldSourceFrames_iff_quotientFrames [Mono i] :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i ↔
      HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X Q π :=
  hasAffineSplitFrames_iff_quotientFrames M i π hπ hc b

include b hc in
/-- Every receiving Scheme has quotient frames from exact quotient data. -/
theorem quotientFieldQuotientFrames_test_of_kernel
    (hk : IsLimit (KernelFork.ofι i hπ))
    (hQ : HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X Q π) (f : Y ⟶ X) :
    HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) Y
      ((Scheme.Modules.pullback f.left).obj Q) (nativeFamilyTestProjection f π) :=
  hasAffineQuotientFrames_test_of_kernel M i π hπ hk hc b hQ f

variable (R : Type u) [CommRing R] [Algebra K R]
  (Q_R : (Spec (CommRingCat.of R)).Modules)
  (π_R : carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R ⟶ Q_R)
  (d_R : Q_R ≅ quotientSheaf (J := Fin (Module.finrank K (complement W))) R)
  (s_R : Q_R ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R)
  (hs_R : s_R ≫ π_R = 𝟙 Q_R)

include hs_R in
/-- The split quotient proves unit ideal of its quotient-coordinate minors. -/
theorem quotientFieldAffineQuotientMinorIdeal_eq_top :
    Ideal.span (Set.range (affineQuotientMinor R b Q_R π_R d_R)) = ⊤ :=
  affineQuotientMinorIdeal_eq_top R b Q_R π_R d_R s_R hs_R

/-- The finite quotient-minor OpenCover of the same affine base. -/
def quotientFieldAffineQuotientOpenCover : (Spec (CommRingCat.of R)).OpenCover :=
  affineQuotientOpenCover R b Q_R π_R d_R s_R hs_R

include hs_R in
/-- Exact finite permutation index, including zero and empty blocks. -/
theorem quotientFieldAffineQuotientOpenCover_finite :
    Finite (affineQuotientOpenCover R b Q_R π_R d_R s_R hs_R).I₀ :=
  affineQuotientOpenCover_finite R b Q_R π_R d_R s_R hs_R

/-- EACH principal open proves the receiving quotient coordinate block invertible. -/
theorem quotientFieldAffineQuotient_local_pivot
    (σ : Equiv.Perm ((Fin (Module.finrank K (complement W))) ⊕ (Fin (Module.finrank K W)))) :
    IsIso (graphSheafSection (quotientPivotBasis b σ)
      (Localization.Away (affineQuotientMinor R b Q_R π_R d_R σ)) ≫
      affineQuotientTestProjection R Q_R π_R (RepresentationProjectiveCharts.localizationInclusion
        (k := K) (affineQuotientMinor R b Q_R π_R d_R σ))) :=
  affineQuotient_local_pivot R b Q_R π_R d_R σ

variable (M_R : (Spec (CommRingCat.of R)).Modules)
  (i_R : M_R ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R)
  (hπ_R : i_R ≫ π_R = 0) (hk_R : IsLimit (KernelFork.ofι i_R hπ_R))

include hk_R in
/-- Every quotient-minor open derives its unique same OLD universal SOURCE classifier. -/
theorem quotientFieldAffineQuotient_local_classification
    (σ : Equiv.Perm ((Fin (Module.finrank K (complement W))) ⊕ (Fin (Module.finrank K W)))) :
    ∃! q : NaiveOrthogonal.affineTest (A := K)
      (Localization.Away (affineQuotientMinor R b Q_R π_R d_R σ)) ⟶ object K
        (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
      AffineUniversalPresentation (Localization.Away (affineQuotientMinor R b Q_R π_R d_R σ))
        (quotientPivotBasis b σ)
        ((Scheme.Modules.pullback (RepresentationProjectiveCharts.localizationInclusion
          (k := K) (affineQuotientMinor R b Q_R π_R d_R σ)).left).obj M_R)
        (affineFamilyTestInclusion (RepresentationProjectiveCharts.localizationInclusion
          (k := K) (affineQuotientMinor R b Q_R π_R d_R σ)) M_R i_R) q :=
  affineQuotient_local_classification R b Q_R π_R d_R M_R i_R hπ_R hk_R σ

end LocalDensityMass.BasedLattice
