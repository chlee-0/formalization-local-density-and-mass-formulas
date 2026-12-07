import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineQuotientPivotCover
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.QuotientFamilyPresheaf

/-! Family presheaf and natural representing equivalence at every rank. -/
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

variable (𝓕 𝓖 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X)

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldUniversalQuotientFamily (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :
    FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X :=
  nativeUniversalQuotientFamily v

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldQuotientFamilyClassifier (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) :=
  nativeQuotientFamilyClassifier b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyClassifier_presented (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    LocallyPresented (nativeQuotientFamilyClassifier b 𝓕) (quotientFamilySource 𝓕) (quotientFamilyInclusion 𝓕) :=
  nativeQuotientFamilyClassifier_presented b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyClassifier_same (𝓕 𝓖 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X)
    (h : QuotientFamilySame 𝓕 𝓖) : nativeQuotientFamilyClassifier b 𝓕 = nativeQuotientFamilyClassifier b 𝓖 :=
  nativeQuotientFamilyClassifier_same b 𝓕 𝓖 h

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamily_same_universal (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    QuotientFamilySame 𝓕 (nativeUniversalQuotientFamily (nativeQuotientFamilyClassifier b 𝓕)) :=
  nativeQuotientFamily_same_universal b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilySame_iff_classifier (𝓕 𝓖 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    QuotientFamilySame 𝓕 𝓖 ↔ nativeQuotientFamilyClassifier b 𝓕 = nativeQuotientFamilyClassifier b 𝓖 :=
  nativeQuotientFamilySame_iff_classifier b 𝓕 𝓖

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyClassifier_universal
    (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :
    nativeQuotientFamilyClassifier b (nativeUniversalQuotientFamily v) = v :=
  nativeQuotientFamilyClassifier_universal b v

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldQuotientFamilyClassEquiv : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X ≃
    (X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :=
  nativeQuotientFamilyClassEquiv (X := X) b

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldQuotientFamilyPullback (f : Y ⟶ X) (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) Y :=
  nativeQuotientFamilyPullback b f 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyClassifier_pullback (f : Y ⟶ X)
    (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    nativeQuotientFamilyClassifier b (nativeQuotientFamilyPullback b f 𝓕) = f ≫ nativeQuotientFamilyClassifier b 𝓕 :=
  nativeQuotientFamilyClassifier_pullback b f 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyPullback_same (f : Y ⟶ X)
    (𝓕 𝓖 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) (h : QuotientFamilySame 𝓕 𝓖) :
    QuotientFamilySame (nativeQuotientFamilyPullback b f 𝓕) (nativeQuotientFamilyPullback b f 𝓖) :=
  nativeQuotientFamilyPullback_same b f 𝓕 𝓖 h

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldQuotientFamilyClassPullback (f : Y ⟶ X) :
    QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X → QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) Y :=
  nativeQuotientFamilyClassPullback b f

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyClassEquiv_pullback (f : Y ⟶ X) (q : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    nativeQuotientFamilyClassEquiv b (nativeQuotientFamilyClassPullback b f q) =
      f ≫ nativeQuotientFamilyClassEquiv b q :=
  nativeQuotientFamilyClassEquiv_pullback b f q

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyPullback_id (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    QuotientFamilySame (nativeQuotientFamilyPullback b (𝟙 X) 𝓕) 𝓕 :=
  nativeQuotientFamilyPullback_id b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    QuotientFamilySame (nativeQuotientFamilyPullback b g (nativeQuotientFamilyPullback b f 𝓕))
      (nativeQuotientFamilyPullback b (g ≫ f) 𝓕) :=
  nativeQuotientFamilyPullback_comp b g f 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyClassPullback_id (q : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    nativeQuotientFamilyClassPullback b (𝟙 X) q = q :=
  nativeQuotientFamilyClassPullback_id b q

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldQuotientFamilyClassPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (q : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X) :
    nativeQuotientFamilyClassPullback b g (nativeQuotientFamilyClassPullback b f q) =
      nativeQuotientFamilyClassPullback b (g ≫ f) q :=
  nativeQuotientFamilyClassPullback_comp b g f q

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldQuotientFamilyPresheaf : (Over (NaiveOrthogonal.Base (A := K)))ᵒᵖ ⥤ Type (u+1) :=
  nativeQuotientFamilyPresheaf b

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldQuotientAtlasHomPresheaf : (Over (NaiveOrthogonal.Base (A := K)))ᵒᵖ ⥤ Type (u+1) :=
  nativeAtlasHomPresheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldQuotientFamilyRepresentingIso : nativeQuotientFamilyPresheaf b ≅
    nativeAtlasHomPresheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) :=
  nativeQuotientFamilyRepresentingIso b

/-- Every quotient family has the whole kernel, without a kernel field. -/
def quotientFieldQuotientFamilyIsKernel :
    IsLimit (KernelFork.ofι (quotientFamilyInclusion 𝓕) (quotientFamilyZero 𝓕)) :=
  quotientFamilyIsKernel b 𝓕

/-- Class conversion at every W and its two ranks. -/
def quotientFieldQuotientSourceClassEquiv :
    QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K))
      (Fin (Module.finrank K (complement W))) X ≃
    FamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K))
      (Fin (Module.finrank K W)) X :=
  nativeQuotientSourceClassEquiv b

/-- Same-data natural comparison to the existing source-family presheaf. -/
def quotientFieldQuotientSourcePresheafIso :
    nativeQuotientFamilyPresheaf b ≅ nativeFamilyPresheaf b :=
  nativeQuotientSourcePresheafIso b

end LocalDensityMass.BasedLattice
