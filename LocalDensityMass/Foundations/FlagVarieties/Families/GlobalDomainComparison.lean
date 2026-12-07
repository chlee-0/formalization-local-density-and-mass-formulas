import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineOverlapClassifiers
import LocalDensityMass.Foundations.GroupSchemes.GlobalDomainComparison

/-! Entire global comparison for every rank and basis. -/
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
variable (X : Over (NaiveOrthogonal.Base (A := K)))
  (v : X ⟶ basisGluedOver (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K)
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))))
  {R : Type u} [CommRing R] [Algebra K R]
  (a : NaiveOrthogonal.affineTest (A := K) R ⟶ X)
  (b : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
    K (L.quotientFieldBorelLineIndex D m hm K → K))
  (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K
    (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
  (M : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X)

/-- Same whole universal source pullback at every rank. -/
abbrev quotientFieldUniversalSource := nativeUniversalSource v

/-- Same family, every W/ranks/all bases/whole triangle. -/
def quotientFieldUniversalInclusion : nativeUniversalSource v ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X :=
  nativeUniversalInclusion v

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldAffineAtlasCarrierIso_eq :
    affineAtlasCarrierIso R b q = nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (q ≫ basisGluedChartOver b) :=
  affineAtlasCarrierIso_eq b q

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldUniversalCarrier_comp :
    (Scheme.Modules.pullback a.left).mapIso (canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) v) ≪≫
      nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) a =
        (Scheme.Modules.pullbackComp a.left v.left).app
          (atlasCarrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) ≪≫
            nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (a ≫ v) :=
  nativeUniversalCarrier_comp v a

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldUniversalInclusion_comp :
    nativeAffineFamilyInclusion a (nativeUniversalSource v) (nativeUniversalInclusion v) =
      ((Scheme.Modules.pullbackComp a.left v.left).app atlasKernelSheaf).hom ≫
        (Scheme.Modules.pullback (a ≫ v).left).map atlasKernelInclusion ≫
          (nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (a ≫ v)).hom :=
  nativeUniversalInclusion_comp v a

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldUniversalInclusion_presentation (h : a ≫ v = q ≫ basisGluedChartOver b) :
    AffineUniversalPresentation R b ((Scheme.Modules.pullback a.left).obj (nativeUniversalSource v))
      (nativeAffineFamilyInclusion a (nativeUniversalSource v) (nativeUniversalInclusion v)) q :=
  nativeUniversalInclusion_presentation v a b q h

/-- Same precise local universal source-presentation condition. -/
abbrev quotientFieldLocallyPresented : Prop := LocallyPresented v M i

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSource_local
    (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback a.left).obj M)
      (nativeAffineFamilyInclusion a M i) q)
    (h : a ≫ v = q ≫ basisGluedChartOver b) :
    ∃ e : (Scheme.Modules.pullback a.left).obj M ≅
        (Scheme.Modules.pullback a.left).obj (nativeUniversalSource v),
      e.hom ≫ (Scheme.Modules.pullback a.left).map (nativeUniversalInclusion v) =
        (Scheme.Modules.pullback a.left).map i ∧
          Mono ((Scheme.Modules.pullback a.left).map (nativeUniversalInclusion v)) :=
  nativeGlobalSource_local v a b q M i hq h

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_exists (hv : LocallyPresented v M i) :
    ∃ e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i ∧
      Mono (nativeUniversalInclusion v) :=
  nativeGlobalSourceIso_exists v M i hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
def quotientFieldGlobalSourceIso (hv : LocallyPresented v M i) : M ≅ nativeUniversalSource v :=
  nativeGlobalSourceIso v M i hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_hom_inclusion (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).hom ≫ nativeUniversalInclusion v = i :=
  nativeGlobalSourceIso_hom_inclusion v M i hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_inv_inclusion (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).inv ≫ i = nativeUniversalInclusion v :=
  nativeGlobalSourceIso_inv_inclusion v M i hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_unique (hv : LocallyPresented v M i)
    (e : M ≅ nativeUniversalSource v) (he : e.hom ≫ nativeUniversalInclusion v = i) :
    e = nativeGlobalSourceIso v M i hv :=
  nativeGlobalSourceIso_unique v M i hv e he

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_existsUnique (hv : LocallyPresented v M i) :
    ∃! e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i :=
  nativeGlobalSourceIso_existsUnique v M i hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_pullback_hom {Y : Scheme.{u}} (f : Y ⟶ X.left)
    (hv : LocallyPresented v M i) :
    (Scheme.Modules.pullback f).map (nativeGlobalSourceIso v M i hv).hom ≫
      (Scheme.Modules.pullback f).map (nativeUniversalInclusion v) =
        (Scheme.Modules.pullback f).map i :=
  nativeGlobalSourceIso_pullback_hom v M i f hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_pullback_inv {Y : Scheme.{u}} (f : Y ⟶ X.left)
    (hv : LocallyPresented v M i) :
    (Scheme.Modules.pullback f).map (nativeGlobalSourceIso v M i hv).inv ≫
      (Scheme.Modules.pullback f).map i =
        (Scheme.Modules.pullback f).map (nativeUniversalInclusion v) :=
  nativeGlobalSourceIso_pullback_inv v M i f hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_hom_inclusion_explicit (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).hom ≫
      (Scheme.Modules.pullback v.left).map atlasKernelInclusion ≫
        (canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) v).hom = i :=
  nativeGlobalSourceIso_hom_inclusion_explicit v M i hv

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldGlobalSourceIso_inv_inclusion_explicit (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).inv ≫ i =
      (Scheme.Modules.pullback v.left).map atlasKernelInclusion ≫
        (canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) v).hom :=
  nativeGlobalSourceIso_inv_inclusion_explicit v M i hv

include b in

/-- Same family, every W/ranks/all bases/whole triangle. -/
theorem quotientFieldFamily_existsUnique_globalSource (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) :
    ∃! w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))),
      LocallyPresented w M i ∧
        ∃! e : M ≅ nativeUniversalSource w, e.hom ≫ nativeUniversalInclusion w = i :=
  nativeFamily_existsUnique_globalSource (b := b) M i hs

end LocalDensityMass.BasedLattice
