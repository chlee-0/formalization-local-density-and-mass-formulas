import LocalDensityMass.Foundations.FlagVarieties.Families.UniversalFamilyMembership
import LocalDensityMass.Foundations.GroupSchemes.FamilyPresheaf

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

variable (𝓕 𝓖 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X)

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldUniversalFamily (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :
    SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X :=
  nativeUniversalFamily v

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldFamilyClassifier (𝓕 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) :=
  nativeFamilyClassifier b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyClassifier_presented (𝓕 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    LocallyPresented (nativeFamilyClassifier b 𝓕) (familySource 𝓕) (familyInclusion 𝓕) :=
  nativeFamilyClassifier_presented b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyClassifier_same (𝓕 𝓖 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X)
    (h : FamilySame 𝓕 𝓖) : nativeFamilyClassifier b 𝓕 = nativeFamilyClassifier b 𝓖 :=
  nativeFamilyClassifier_same b 𝓕 𝓖 h

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamily_same_universal (𝓕 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    FamilySame 𝓕 (nativeUniversalFamily (nativeFamilyClassifier b 𝓕)) :=
  nativeFamily_same_universal b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilySame_iff_classifier (𝓕 𝓖 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    FamilySame 𝓕 𝓖 ↔ nativeFamilyClassifier b 𝓕 = nativeFamilyClassifier b 𝓖 :=
  nativeFamilySame_iff_classifier b 𝓕 𝓖

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyClassifier_universal
    (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :
    nativeFamilyClassifier b (nativeUniversalFamily v) = v :=
  nativeFamilyClassifier_universal b v

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldFamilyClassEquiv : FamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X ≃
    (X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :=
  nativeFamilyClassEquiv (X := X) b

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldFamilyPullback (f : Y ⟶ X) (𝓕 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) Y :=
  nativeFamilyPullback b f 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyClassifier_pullback (f : Y ⟶ X)
    (𝓕 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    nativeFamilyClassifier b (nativeFamilyPullback b f 𝓕) = f ≫ nativeFamilyClassifier b 𝓕 :=
  nativeFamilyClassifier_pullback b f 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyPullback_same (f : Y ⟶ X)
    (𝓕 𝓖 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) (h : FamilySame 𝓕 𝓖) :
    FamilySame (nativeFamilyPullback b f 𝓕) (nativeFamilyPullback b f 𝓖) :=
  nativeFamilyPullback_same b f 𝓕 𝓖 h

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldFamilyClassPullback (f : Y ⟶ X) :
    FamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X → FamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) Y :=
  nativeFamilyClassPullback b f

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyClassEquiv_pullback (f : Y ⟶ X) (q : FamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    nativeFamilyClassEquiv b (nativeFamilyClassPullback b f q) =
      f ≫ nativeFamilyClassEquiv b q :=
  nativeFamilyClassEquiv_pullback b f q

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyPullback_id (𝓕 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    FamilySame (nativeFamilyPullback b (𝟙 X) 𝓕) 𝓕 :=
  nativeFamilyPullback_id b 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (𝓕 : SplitQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    FamilySame (nativeFamilyPullback b g (nativeFamilyPullback b f 𝓕))
      (nativeFamilyPullback b (g ≫ f) 𝓕) :=
  nativeFamilyPullback_comp b g f 𝓕

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyClassPullback_id (q : FamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    nativeFamilyClassPullback b (𝟙 X) q = q :=
  nativeFamilyClassPullback_id b q

/-- Same ramified context and families at every W/ranks. -/
theorem quotientFieldFamilyClassPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (q : FamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K W)) X) :
    nativeFamilyClassPullback b g (nativeFamilyClassPullback b f q) =
      nativeFamilyClassPullback b (g ≫ f) q :=
  nativeFamilyClassPullback_comp b g f q

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldFamilyPresheaf : (Over (NaiveOrthogonal.Base (A := K)))ᵒᵖ ⥤ Type (u+1) :=
  nativeFamilyPresheaf b

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldAtlasHomPresheaf : (Over (NaiveOrthogonal.Base (A := K)))ᵒᵖ ⥤ Type (u+1) :=
  nativeAtlasHomPresheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))

/-- Same ramified context and families at every W/ranks. -/
def quotientFieldFamilyRepresentingIso : nativeFamilyPresheaf b ≅
    nativeAtlasHomPresheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) :=
  nativeFamilyRepresentingIso b

end LocalDensityMass.BasedLattice
