import LocalDensityMass.Foundations.FlagVarieties.Families.GlobalTestChange
import LocalDensityMass.Foundations.GroupSchemes.UniversalFamilyMembership

/-! Membership of the same universal family for every rank and basis. -/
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
  (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
  (M N : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X)
  (j : N ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X)
  (b : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K))


/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldUniversal_locallyPresented :
    LocallyPresented v (nativeUniversalSource v) (nativeUniversalInclusion v) :=
  nativeUniversal_locallyPresented v

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldLocallyPresented_iso_transport (e : M ≅ N) (he : e.hom ≫ j = i)
    (hv : LocallyPresented v N j) : LocallyPresented v M i :=
  nativeLocallyPresented_iso_transport v M N i j e he hv

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldLocallyPresented_hasAffineSplitFrames (hv : LocallyPresented v M i) :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i :=
  nativeLocallyPresented_hasAffineSplitFrames v M i hv

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldUniversal_hasAffineSplitFrames :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X (nativeUniversalSource v) (nativeUniversalInclusion v) :=
  nativeUniversal_hasAffineSplitFrames v

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldLocallyPresented_iff_sourceIso :
    LocallyPresented v M i ↔
      ∃ e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i :=
  nativeLocallyPresented_iff_sourceIso v M i

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldUniversal_classifier_unique
    (w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (hw : LocallyPresented w (nativeUniversalSource v) (nativeUniversalInclusion v)) : w = v :=
  nativeUniversal_classifier_unique v w hw

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldUniversal_sourceIso_refl :
    nativeGlobalSourceIso v _ _ (nativeUniversal_locallyPresented v) = Iso.refl _ :=
  nativeUniversal_sourceIso_refl v

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldUniversal_mono : Mono (nativeUniversalInclusion v) :=
  nativeUniversal_mono v

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldUniversal_quotientIso_refl :
    nativeGlobalQuotientIso v _ _ (nativeUniversal_locallyPresented v)
      (nativeUniversalProjection v) (nativeUniversal_zero v) (nativeUniversalIsCokernel v) =
        Iso.refl _ :=
  nativeUniversal_quotientIso_refl v

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldUniversal_sourceIso_classifier
    (w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (e : nativeUniversalSource v ≅ nativeUniversalSource w)
    (he : e.hom ≫ nativeUniversalInclusion w = nativeUniversalInclusion v) : w = v :=
  nativeUniversal_sourceIso_classifier v w e he

/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldSourceIso_hasAffineSplitFrames (e : M ≅ nativeUniversalSource v)
    (he : e.hom ≫ nativeUniversalInclusion v = i) : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i :=
  nativeSourceIso_hasAffineSplitFrames v M i e he

include b in
/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldHasAffineSplitFrames_iff_sourceIso :
    HasAffineSplitFrames (Fin (Module.finrank K W)) X M i ↔
      ∃ (w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
        (e : M ≅ nativeUniversalSource w), e.hom ≫ nativeUniversalInclusion w = i :=
  hasAffineSplitFrames_iff_sourceIso M i b

include b in
/-- Same ramified context, every W and source/complement ranks. -/
theorem quotientFieldHasAffineSplitFrames_test (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i)
    {Y : Over (NaiveOrthogonal.Base (A := K))} (f : Y ⟶ X) :
    HasAffineSplitFrames (Fin (Module.finrank K W)) Y ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) :=
  hasAffineSplitFrames_test M i b hs f

end LocalDensityMass.BasedLattice
