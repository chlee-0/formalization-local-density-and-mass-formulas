import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineSplitFramePivots
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffinePivotRefinement

/-! Arbitrary-base affine pivot refinement for every rank and basis. -/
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
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (j : NaiveOrthogonal.affineTest (A := K) R ⟶ X)
  (b : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
    K (L.quotientFieldBorelLineIndex D m hm K → K))
  (M : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X)
  (e : (Scheme.Modules.pullback j.left).obj M ≅ graphSheaf (I := Fin (Module.finrank K W)) R)
  (r : carrierSheaf (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K) R ⟶
    (Scheme.Modules.pullback j.left).obj M)
  (hr : nativeAffineFamilyInclusion j M i ≫ r = 𝟙 _)

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldFamilyCarrier_atlas :
    nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) =
      atlasCarrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) :=
  nativeFamilyCarrier_atlas (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffineCarrierIso_comp
    (f : NaiveOrthogonal.affineTest (A := K) S ⟶ NaiveOrthogonal.affineTest (A := K) R) :
    (Scheme.Modules.pullback f.left).mapIso (nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) j) ≪≫
      affineTestCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) f =
        (Scheme.Modules.pullbackComp f.left j.left).app (nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X) ≪≫
          nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (f ≫ j) :=
  nativeAffineCarrierIso_comp (V := (L.quotientFieldBorelLineIndex D m hm K → K)) j f

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffineFamilyInclusion_comp (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X)
    (f : NaiveOrthogonal.affineTest (A := K) S ⟶ NaiveOrthogonal.affineTest (A := K) R) :
    affineFamilyTestInclusion f ((Scheme.Modules.pullback j.left).obj M)
      (nativeAffineFamilyInclusion j M i) =
        ((Scheme.Modules.pullbackComp f.left j.left).app M).hom ≫
          nativeAffineFamilyInclusion (f ≫ j) M i :=
  nativeAffineFamilyInclusion_comp j M i f

/-- Same family/ranks/all bases on every base Scheme. -/
def quotientFieldAffinePivotMap (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    NaiveOrthogonal.affineTest (A := K)
      (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)) ⟶ X :=
  nativeAffinePivotMap j b M i e σ

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffinePivotMap_pivot (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    IsIso (nativeAffineFamilyInclusion (nativeAffinePivotMap j b M i e σ) M i ≫
      graphSheafRetraction (permutationBasis b σ)
        (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ))) :=
  nativeAffinePivotMap_pivot j b M i e σ

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffinePivotMap_classification (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    ∃! q : NaiveOrthogonal.affineTest (A := K)
      (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)) ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
      AffineUniversalPresentation
        (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ))
        (permutationBasis b σ)
        ((Scheme.Modules.pullback (nativeAffinePivotMap j b M i e σ).left).obj M)
        (nativeAffineFamilyInclusion (nativeAffinePivotMap j b M i e σ) M i) q :=
  nativeAffinePivotMap_classification j b M i e σ

include hr in
/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffinePivotMap_cover (x : X.left) (hx : x ∈ Set.range j.left) :
    ∃ (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))))
      (y : (NaiveOrthogonal.affineTest (A := K)
        (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ))).left),
      (nativeAffinePivotMap j b M i e σ).left y = x :=
  nativeAffinePivotMap_cover j b M i e r hr x hx

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffinePivotMap_open (hj : IsOpenImmersion j.left) (σ : Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    IsOpenImmersion (nativeAffinePivotMap j b M i e σ).left :=
  nativeAffinePivotMap_open j b M i e hj σ

/-- Same every W/ranks, precise local source-frame/splitting predicate. -/
abbrev quotientFieldHasAffineSplitFrames : Prop :=
  HasAffineSplitFrames (Fin (Module.finrank K W)) X M i

include b in
/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldFamily_pivot_at (h : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) (x : X.left) :
    ∃ (R : CommAlgCat K) (g : NaiveOrthogonal.affineTest (A := K) R ⟶ X),
      IsOpenImmersion g.left ∧ x ∈ Set.range g.left ∧
        ∃ c : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K),
          IsIso (nativeAffineFamilyInclusion g M i ≫ graphSheafRetraction c R) :=
  nativeFamily_pivot_at b M i h x

include b in
/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldFamily_classification_at (h : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) (x : X.left) :
    ∃ (R : CommAlgCat K) (g : NaiveOrthogonal.affineTest (A := K) R ⟶ X),
      IsOpenImmersion g.left ∧ x ∈ Set.range g.left ∧
        ∃ c : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K),
          ∃! q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback g.left).obj M)
              (nativeAffineFamilyInclusion g M i) q :=
  nativeFamily_classification_at b M i h x

variable (α : Type u) (Rα : α → CommAlgCat K)
  (jα : ∀ a, NaiveOrthogonal.affineTest (A := K) (Rα a) ⟶ X)
  (hjα : ∀ a, IsOpenImmersion (jα a).left)
  (joint : ∀ x : X.left, ∃ a, ∃ y, (jα a).left y = x)
  (frames : ∀ a, (Scheme.Modules.pullback (jα a).left).obj M ≅ graphSheaf (I := Fin (Module.finrank K W)) (Rα a))
  (splits : ∀ a, carrierSheaf (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K) (Rα a) ⟶
    (Scheme.Modules.pullback (jα a).left).obj M)
  (hsplits : ∀ a, nativeAffineFamilyInclusion (jα a) M i ≫ splits a = 𝟙 _)

include b hjα joint frames splits hsplits in
/-- Same family/ranks/all bases on every base Scheme. -/
def quotientFieldAffineRefinementCover : X.left.OpenCover :=
  nativeAffineRefinementCover b M i α Rα jα hjα joint frames splits hsplits

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffineRefinementCover_f (p : α × Equiv.Perm ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W))))) :
    (nativeAffineRefinementCover b M i α Rα jα hjα joint frames splits hsplits).f p =
      (nativeAffinePivotMap (jα p.1) b M i (frames p.1) p.2).left :=
  nativeAffineRefinementCover_f b M i α Rα jα hjα joint frames splits hsplits p

/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldAffineRefinementCover_finite [Finite α] :
    Finite (nativeAffineRefinementCover b M i α Rα jα hjα joint frames splits hsplits).I₀ :=
  nativeAffineRefinementCover_finite b M i α Rα jα hjα joint frames splits hsplits

include hjα joint frames splits hsplits in
/-- Same family/ranks/all bases on every base Scheme. -/
theorem quotientFieldHasAffineSplitFrames_of_cover : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i :=
  HasAffineSplitFrames_of_cover M i α Rα jα hjα joint frames splits hsplits

end LocalDensityMass.BasedLattice
