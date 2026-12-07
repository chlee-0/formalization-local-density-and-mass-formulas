import LocalDensityMass.Foundations.FlagVarieties.Families.AffineQuotientFrames
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientPivotKernel

/-! Quotient kernel pivots and source-frame converse at every rank. -/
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

/-- Exact local quotient kernel pivots imply frames at ranks. -/
theorem quotientFieldQuotientKernelPivots_sourceFrames
    (h : HasAffineQuotientKernelPivots (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (complement W))) M i π hπ) :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i :=
  hasAffineQuotientKernelPivots_sourceFrames M i π hπ h

include b hc in
/-- Frames plus cokernel provide exact quotient kernel pivots. -/
theorem quotientFieldSourceFrames_quotientKernelPivots
    (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) :
    HasAffineQuotientKernelPivots (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (complement W))) M i π hπ :=
  hasAffineSplitFrames_quotientKernelPivots M i π hπ hc b hs

include b hc in
/-- Exact SOURCE class reformulation under the same supplied cokernel. -/
theorem quotientFieldSourceFrames_iff_quotientKernelPivots :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i ↔
      HasAffineQuotientKernelPivots (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (complement W))) M i π hπ :=
  hasAffineSplitFrames_iff_quotientKernelPivots M i π hπ hc b

include b hc in
/-- Every scheme test has quotient kernel pivots without receiving exactness input. -/
theorem quotientFieldQuotientKernelPivots_test
    (h : HasAffineQuotientKernelPivots (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (complement W))) M i π hπ) (f : Y ⟶ X) :
    HasAffineQuotientKernelPivots (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (complement W)))
      ((Scheme.Modules.pullback f.left).obj M) (nativeFamilyTestInclusion f M i)
      (nativeFamilyTestProjection f π) (nativeFamilyTest_zero f M i π hπ) :=
  hasAffineQuotientKernelPivots_test M i π hπ hc b h f

/-- Every universal family has exact quotient kernel pivots. -/
theorem quotientFieldUniversal_quotientKernelPivots :
    HasAffineQuotientKernelPivots (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (complement W))) (nativeUniversalSource v)
      (nativeUniversalInclusion v) (nativeUniversalProjection v) (nativeUniversal_zero v) :=
  nativeUniversal_quotientKernelPivots v

include b in
/-- Family DATA supplies exact quotient kernel pivots at ranks. -/
theorem quotientFieldFamily_quotientKernelPivots :
    HasAffineQuotientKernelPivots (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (complement W))) (familySource 𝓕) (familyInclusion 𝓕)
      (familyProjection 𝓕) (familyZero 𝓕) :=
  nativeFamily_quotientKernelPivots b 𝓕

variable (R : CommAlgCat K) (a : NaiveOrthogonal.affineTest (A := K) R ⟶ X)
  (hk : IsLimit (KernelFork.ofι (nativeAffineFamilyInclusion a M i)
    (nativeAffineFamily_zero a M i π hπ)))
  [IsIso (graphSheafSection b R ≫ nativeAffineFamilyProjection a π)]

include hk in
/-- Local kernel gets whole frame, both triangles and retraction. -/
theorem quotientFieldAffineQuotientPivot_sourceFrame :
    ∃ (B : Matrix (Fin (Module.finrank K (complement W))) (Fin (Module.finrank K W)) R)
      (e : (Scheme.Modules.pullback a.left).obj M ≅ graphSheaf (I := Fin (Module.finrank K W)) R),
      e.hom ≫ graphSheafInclusion b R B = nativeAffineFamilyInclusion a M i ∧
      e.inv ≫ nativeAffineFamilyInclusion a M i = graphSheafInclusion b R B ∧
      nativeAffineFamilyInclusion a M i ≫ (graphSheafRetraction b R ≫ e.inv) = 𝟙 _ :=
  affineQuotientPivot_sourceFrame b R _ _ (nativeAffineFamilyProjection a π)
    (nativeAffineFamily_zero a M i π hπ) hk

include hk in
/-- Same OLD unique local classifier, derived from quotient pivot and whole kernel. -/
theorem quotientFieldAffineQuotientPivot_sourcePresentation :
    ∃! q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K
      (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
      AffineUniversalPresentation R b ((Scheme.Modules.pullback a.left).obj M)
        (nativeAffineFamilyInclusion a M i) q :=
  affineQuotientPivot_sourcePresentation b R _ _ (nativeAffineFamilyProjection a π)
    (nativeAffineFamily_zero a M i π hπ) hk

end LocalDensityMass.BasedLattice
