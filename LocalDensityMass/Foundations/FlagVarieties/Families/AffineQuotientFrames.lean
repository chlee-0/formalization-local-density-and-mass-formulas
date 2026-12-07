import LocalDensityMass.Foundations.FlagVarieties.Families.FamilyPresheaf
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineQuotientFrames

/-! Quotient frames and whole kernel at every rank. -/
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

include b hπ hc in
/-- Same ramified context and source/complement ranks; supplied cokernel. -/
theorem quotientFieldSourceFrames_quotientFrames
    (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) :
    HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X Q π :=
  hasAffineSplitFrames_quotientFrames M i π hπ hc b hs

include hπ hc in
/-- Same locally presented source and supplied cokernel. -/
theorem quotientFieldLocallyPresented_quotientFrames
    (hv : LocallyPresented v M i) :
    HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X Q π :=
  nativeLocallyPresented_hasAffineQuotientFrames M i π hπ hc v hv

/-- Same universal quotient, every W and ranks. -/
theorem quotientFieldUniversal_quotientFrames :
    HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X
      (nativeUniversalQuotient v) (nativeUniversalProjection v) :=
  nativeUniversal_hasAffineQuotientFrames v

include b hπ hc in
/-- Every scheme test, with receiving exactness proved. -/
theorem quotientFieldSourceFrames_testQuotientFrames
    (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) (f : Y ⟶ X) :
    HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) Y
      ((Scheme.Modules.pullback f.left).obj Q) (nativeFamilyTestProjection f π) :=
  hasAffineSplitFrames_test_quotientFrames M i π hπ hc b hs f

include b in
/-- Family data, with no additional quotient-frame premise. -/
theorem quotientFieldFamily_quotientFrames :
    HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) X
      (familyQuotient 𝓕) (familyProjection 𝓕) :=
  nativeFamily_hasAffineQuotientFrames b 𝓕

include b in
/-- Pulled family data has receiving quotient frames. -/
theorem quotientFieldFamilyPullback_quotientFrames (f : Y ⟶ X) :
    HasAffineQuotientFrames (Fin (Module.finrank K (complement W))) Y
      (familyQuotient (nativeFamilyPullback b f 𝓕)) (familyProjection (nativeFamilyPullback b f 𝓕)) :=
  nativeFamilyPullback_hasAffineQuotientFrames b f 𝓕

/-- Whole kernel from frames and supplied cokernel. -/
def quotientFieldSourceFramesKernel
    (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) :
    IsLimit (KernelFork.ofι i hπ) :=
  hasAffineSplitFrames_kernel M i π hπ hc b hs

/-- Whole receiving kernel for this precise class, without a preservation premise. -/
def quotientFieldSourceFramesTestKernel
    (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) (f : Y ⟶ X) :
    IsLimit (KernelFork.ofι (nativeFamilyTestInclusion f M i) (nativeFamilyTest_zero f M i π hπ)) :=
  hasAffineSplitFrames_test_kernel M i π hπ hc b hs f

end LocalDensityMass.BasedLattice
