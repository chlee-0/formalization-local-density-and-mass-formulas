import LocalDensityMass.Foundations.FlagVarieties.Families.GlobalQuotientComparison
import LocalDensityMass.Foundations.GroupSchemes.GlobalTestChange

/-! Global Scheme-test classifier and comparison coherence for every rank and basis. -/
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
variable (X Y : Over (NaiveOrthogonal.Base (A := K))) (f : Y ⟶ X)
  (v : X ⟶ basisGluedOver (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K)
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))))
  (M : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X)
  {Q : X.left.Modules}
  (π : nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- Same ramified family and scheme test diagram at every rank. -/
def quotientFieldFamilyTestInclusion : (Scheme.Modules.pullback f.left).obj M ⟶ nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) Y :=
  nativeFamilyTestInclusion f M i

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldFamilyTestCarrier_comp {S : Type u} [CommRing S] [Algebra K S]
    (a : NaiveOrthogonal.affineTest (A := K) S ⟶ Y) :
    (Scheme.Modules.pullback a.left).mapIso (canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) f) ≪≫
      nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) a =
        (Scheme.Modules.pullbackComp a.left f.left).app (nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X) ≪≫
          nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (a ≫ f) :=
  nativeFamilyTestCarrier_comp f a

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldAffineFamilyInclusion_test_comp (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X)
    {S : Type u} [CommRing S] [Algebra K S]
    (a : NaiveOrthogonal.affineTest (A := K) S ⟶ Y) :
    nativeAffineFamilyInclusion a ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) =
        ((Scheme.Modules.pullbackComp a.left f.left).app M).hom ≫
          nativeAffineFamilyInclusion (a ≫ f) M i :=
  nativeAffineFamilyInclusion_test_comp f M i a

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldLocallyPresented_test (hv : LocallyPresented v M i) :
    LocallyPresented (f ≫ v) ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) :=
  nativeLocallyPresented_test f v M i hv

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldFamily_classifyingMap_test_unique (hv : LocallyPresented v M i)
    (w : Y ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (hw : LocallyPresented w ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i)) : w = f ≫ v :=
  nativeFamily_classifyingMap_test_unique f v M i hv w hw

include v in

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldFamily_classifyingMap_test_existsUnique (hv : LocallyPresented v M i) :
    ∃! w : Y ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))),
      LocallyPresented w ((Scheme.Modules.pullback f.left).obj M)
        (nativeFamilyTestInclusion f M i) :=
  nativeFamily_classifyingMap_test_existsUnique f v M i hv

/-- Same ramified family and scheme test diagram at every rank. -/
def quotientFieldUniversalSourceTestIso :
    (Scheme.Modules.pullback f.left).obj (nativeUniversalSource v) ≅ nativeUniversalSource (f ≫ v) :=
  nativeUniversalSourceTestIso f v

/-- Same ramified family and scheme test diagram at every rank. -/
def quotientFieldUniversalQuotientTestIso :
    (Scheme.Modules.pullback f.left).obj (nativeUniversalQuotient v) ≅ nativeUniversalQuotient (f ≫ v) :=
  nativeUniversalQuotientTestIso f v

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldUniversalCarrier_test_comp :
    (Scheme.Modules.pullback f.left).mapIso (canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) v) ≪≫
      canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) f =
        (Scheme.Modules.pullbackComp f.left v.left).app atlasCarrierSheaf ≪≫
          canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (f ≫ v) :=
  nativeUniversalCarrier_test_comp f v

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldUniversalSourceTestIso_inclusion :
    (nativeUniversalSourceTestIso f v).hom ≫ nativeUniversalInclusion (f ≫ v) =
      nativeFamilyTestInclusion f (nativeUniversalSource v) (nativeUniversalInclusion v) :=
  nativeUniversalSourceTestIso_inclusion f v

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldGlobalSourceIso_test (hv : LocallyPresented v M i) :
    nativeGlobalSourceIso (f ≫ v) ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) (nativeLocallyPresented_test f v M i hv) =
        (Scheme.Modules.pullback f.left).mapIso (nativeGlobalSourceIso v M i hv) ≪≫
          nativeUniversalSourceTestIso f v :=
  nativeGlobalSourceIso_test f v M i hv

/-- Same ramified family and scheme test diagram at every rank. -/
def quotientFieldFamilyTestProjection : nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) Y ⟶ (Scheme.Modules.pullback f.left).obj Q :=
  nativeFamilyTestProjection f π

include hπ in

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldFamilyTest_zero :
    nativeFamilyTestInclusion f M i ≫ nativeFamilyTestProjection f π = 0 :=
  nativeFamilyTest_zero f M i π hπ

/-- Same ramified family and scheme test diagram at every rank. -/
def quotientFieldFamilyTestIsCokernel :
    IsColimit (CokernelCofork.ofπ (nativeFamilyTestProjection f π) (nativeFamilyTest_zero f M i π hπ)) :=
  nativeFamilyTestIsCokernel f M i π hπ hc

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldUniversalQuotientTestIso_projection :
    nativeFamilyTestProjection f (nativeUniversalProjection v) ≫
      (nativeUniversalQuotientTestIso f v).hom = nativeUniversalProjection (f ≫ v) :=
  nativeUniversalQuotientTestIso_projection f v

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldGlobalQuotientIso_test (hv : LocallyPresented v M i) :
    nativeGlobalQuotientIso (f ≫ v) ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) (nativeLocallyPresented_test f v M i hv)
      (nativeFamilyTestProjection f π) (nativeFamilyTest_zero f M i π hπ)
      (nativeFamilyTestIsCokernel f M i π hπ hc) =
        (Scheme.Modules.pullback f.left).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc) ≪≫
          nativeUniversalQuotientTestIso f v :=
  nativeGlobalQuotientIso_test f v M i π hπ hc hv

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldFamily_classifyingMap_test_id (hv : LocallyPresented v M i)
    (w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (hw : LocallyPresented w ((Scheme.Modules.pullback (𝟙 X.left)).obj M)
      (nativeFamilyTestInclusion (𝟙 X) M i)) : w = v :=
  nativeFamily_classifyingMap_test_id v M i hv w hw

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldFamily_classifyingMap_test_comp (hv : LocallyPresented v M i)
    {Z : Over (NaiveOrthogonal.Base (A := K))} (g : Z ⟶ Y)
    (w : Z ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (hw : LocallyPresented w
      ((Scheme.Modules.pullback g.left).obj ((Scheme.Modules.pullback f.left).obj M))
      (nativeFamilyTestInclusion g _ (nativeFamilyTestInclusion f M i))) : w = (g ≫ f) ≫ v :=
  nativeFamily_classifyingMap_test_comp f v M i hv g w hw

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldUniversalSourceTestIso_id :
    nativeUniversalSourceTestIso (𝟙 X) v ≪≫
      (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasKernelSheaf =
        (Scheme.Modules.pullbackId X.left).app (nativeUniversalSource v) :=
  nativeUniversalSourceTestIso_id v

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldUniversalQuotientTestIso_id :
    nativeUniversalQuotientTestIso (𝟙 X) v ≪≫
      (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasQuotientSheaf =
        (Scheme.Modules.pullbackId X.left).app (nativeUniversalQuotient v) :=
  nativeUniversalQuotientTestIso_id v

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldUniversalSourceTestIso_comp {Z : Over (NaiveOrthogonal.Base (A := K))} (g : Z ⟶ Y) :
    (Scheme.Modules.pullback g.left).mapIso (nativeUniversalSourceTestIso f v) ≪≫
      nativeUniversalSourceTestIso g (f ≫ v) =
        (Scheme.Modules.pullbackComp g.left f.left).app (nativeUniversalSource v) ≪≫
          nativeUniversalSourceTestIso (g ≫ f) v ≪≫
            (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasKernelSheaf :=
  nativeUniversalSourceTestIso_comp f v g

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldUniversalQuotientTestIso_comp {Z : Over (NaiveOrthogonal.Base (A := K))} (g : Z ⟶ Y) :
    (Scheme.Modules.pullback g.left).mapIso (nativeUniversalQuotientTestIso f v) ≪≫
      nativeUniversalQuotientTestIso g (f ≫ v) =
        (Scheme.Modules.pullbackComp g.left f.left).app (nativeUniversalQuotient v) ≪≫
          nativeUniversalQuotientTestIso (g ≫ f) v ≪≫
            (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasQuotientSheaf :=
  nativeUniversalQuotientTestIso_comp f v g

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldGlobalSourceIso_test_id (hv : LocallyPresented v M i) :
    nativeGlobalSourceIso ((𝟙 X) ≫ v) ((Scheme.Modules.pullback (𝟙 X.left)).obj M)
      (nativeFamilyTestInclusion (𝟙 X) M i) (nativeLocallyPresented_test (𝟙 X) v M i hv) ≪≫
        (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasKernelSheaf =
          (Scheme.Modules.pullbackId X.left).app M ≪≫ nativeGlobalSourceIso v M i hv :=
  nativeGlobalSourceIso_test_id v M i hv

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldGlobalQuotientIso_test_id (hv : LocallyPresented v M i) :
    nativeGlobalQuotientIso ((𝟙 X) ≫ v) ((Scheme.Modules.pullback (𝟙 X.left)).obj M)
      (nativeFamilyTestInclusion (𝟙 X) M i) (nativeLocallyPresented_test (𝟙 X) v M i hv)
      (nativeFamilyTestProjection (𝟙 X) π) (nativeFamilyTest_zero (𝟙 X) M i π hπ)
      (nativeFamilyTestIsCokernel (𝟙 X) M i π hπ hc) ≪≫
        (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasQuotientSheaf =
          (Scheme.Modules.pullbackId X.left).app Q ≪≫ nativeGlobalQuotientIso v M i hv π hπ hc :=
  nativeGlobalQuotientIso_test_id v M i π hπ hc hv

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldGlobalSourceIso_test_comp (hv : LocallyPresented v M i)
    {Z : Over (NaiveOrthogonal.Base (A := K))} (g : Z ⟶ Y) :
    nativeGlobalSourceIso (g ≫ (f ≫ v))
      ((Scheme.Modules.pullback g.left).obj ((Scheme.Modules.pullback f.left).obj M))
      (nativeFamilyTestInclusion g _ (nativeFamilyTestInclusion f M i))
      (nativeLocallyPresented_test g (f ≫ v) _ _ (nativeLocallyPresented_test f v M i hv)) =
        (Scheme.Modules.pullbackComp g.left f.left).app M ≪≫
          (Scheme.Modules.pullback (g.left ≫ f.left)).mapIso (nativeGlobalSourceIso v M i hv) ≪≫
            nativeUniversalSourceTestIso (g ≫ f) v ≪≫
              (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasKernelSheaf :=
  nativeGlobalSourceIso_test_comp f v M i hv g

/-- Same ramified family and scheme test diagram at every rank. -/
theorem quotientFieldGlobalQuotientIso_test_comp (hv : LocallyPresented v M i)
    {Z : Over (NaiveOrthogonal.Base (A := K))} (g : Z ⟶ Y) :
    let Mf := (Scheme.Modules.pullback f.left).obj M
    let if_ := nativeFamilyTestInclusion f M i
    let hfv := nativeLocallyPresented_test f v M i hv
    let πf := nativeFamilyTestProjection f π
    let hπf := nativeFamilyTest_zero f M i π hπ
    let hcf := nativeFamilyTestIsCokernel f M i π hπ hc
    nativeGlobalQuotientIso (g ≫ (f ≫ v)) ((Scheme.Modules.pullback g.left).obj Mf)
      (nativeFamilyTestInclusion g Mf if_) (nativeLocallyPresented_test g (f ≫ v) Mf if_ hfv)
      (nativeFamilyTestProjection g πf) (nativeFamilyTest_zero g Mf if_ πf hπf)
      (nativeFamilyTestIsCokernel g Mf if_ πf hπf hcf) =
        (Scheme.Modules.pullbackComp g.left f.left).app Q ≪≫
          (Scheme.Modules.pullback (g.left ≫ f.left)).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc) ≪≫
            nativeUniversalQuotientTestIso (g ≫ f) v ≪≫
              (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasQuotientSheaf :=
  nativeGlobalQuotientIso_test_comp f v M i π hπ hc hv g

end LocalDensityMass.BasedLattice
