import LocalDensityMass.Foundations.FlagVarieties.Charts.AffinePivotRefinement
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineOverlapClassifiers

/-! Overlap compatibility and global classifier gluing for every rank and basis. -/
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
section EqualTests
variable (X : Over (NaiveOrthogonal.Base (A := K)))
  {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra K R] [Algebra K S] [Algebra K T]
  (j l : NaiveOrthogonal.affineTest (A := K) R ⟶ X) (h : j = l)
  (b c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
    K (L.quotientFieldBorelLineIndex D m hm K → K))
  (M : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X)

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffineCarrierIso_congr :
    (Scheme.Modules.pullbackCongr (congrArg (fun v : NaiveOrthogonal.affineTest (A := K) R ⟶ X => v.left) h)).app
        (nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X) ≪≫ nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) l =
      nativeAffineCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) j :=
  nativeAffineCarrierIso_congr (V := (L.quotientFieldBorelLineIndex D m hm K → K)) j l h

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffineFamilyInclusion_congr (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X) :
    ((Scheme.Modules.pullbackCongr (congrArg (fun v : NaiveOrthogonal.affineTest (A := K) R ⟶ X => v.left) h)).app M).hom ≫
      nativeAffineFamilyInclusion l M i = nativeAffineFamilyInclusion j M i :=
  nativeAffineFamilyInclusion_congr j l h M i

include h in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentation_congr (b : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X)
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback j.left).obj M)
      (nativeAffineFamilyInclusion j M i) q) :
    AffineUniversalPresentation R b ((Scheme.Modules.pullback l.left).obj M)
      (nativeAffineFamilyInclusion l M i) q :=
  nativeAffinePresentation_congr j l h b M i q hq
end EqualTests
variable (X : Over (NaiveOrthogonal.Base (A := K)))
  {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra K R] [Algebra K S] [Algebra K T]
  (j : NaiveOrthogonal.affineTest (A := K) R ⟶ X)
  (M : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X)
  (b c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
    K (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentation_comp (b : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback j.left).obj M)
      (nativeAffineFamilyInclusion j M i) q)
    (f : NaiveOrthogonal.affineTest (A := K) T ⟶ NaiveOrthogonal.affineTest (A := K) R) :
    AffineUniversalPresentation T b ((Scheme.Modules.pullback (f ≫ j).left).obj M)
      (nativeAffineFamilyInclusion (f ≫ j) M i) (f ≫ q) :=
  nativeAffinePresentation_comp j M i b q hq f
variable (l : NaiveOrthogonal.affineTest (A := K) S ⟶ X)
  (f : NaiveOrthogonal.affineTest (A := K) T ⟶ NaiveOrthogonal.affineTest (A := K) R)
  (g : NaiveOrthogonal.affineTest (A := K) T ⟶ NaiveOrthogonal.affineTest (A := K) S)
  (h : f ≫ j = g ≫ l)
  (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
  (r : NaiveOrthogonal.affineTest (A := K) S ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
  (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback j.left).obj M)
    (nativeAffineFamilyInclusion j M i) q)
  (hr : AffineUniversalPresentation S c ((Scheme.Modules.pullback l.left).obj M)
    (nativeAffineFamilyInclusion l M i) r)

include h hq hr in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentations_overlap_eq :
    (f ≫ q) ≫ basisGluedChartOver b = (g ≫ r) ≫ basisGluedChartOver c :=
  nativeAffinePresentations_overlap_eq j M i l f g h b c q r hq hr

include h hq hr in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentations_overlap_eq_left :
    f.left ≫ q.left ≫ basisGluedChart b = g.left ≫ r.left ≫ basisGluedChart c :=
  nativeAffinePresentations_overlap_eq_left j M i l f g h b c q r hq hr

include h hq hr in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentations_overlap_existsUnique :
    ∃! z : NaiveOrthogonal.affineTest (A := K) T ⟶ overlapObject (basisMatrix b c),
      z ≫ overlapInclusion (basisMatrix b c) = f ≫ q ∧
        z ≫ overlapSender (basisMatrix b c) = g ≫ r :=
  nativeAffinePresentations_overlap_existsUnique j M i l f g h b c q r hq hr

include hq hr in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentations_common_eq
    {Y : Over (NaiveOrthogonal.Base (A := K))}
    (a : Y ⟶ NaiveOrthogonal.affineTest (A := K) R)
    (d : Y ⟶ NaiveOrthogonal.affineTest (A := K) S) (had : a ≫ j = d ≫ l) :
    a ≫ q ≫ basisGluedChartOver b = d ≫ r ≫ basisGluedChartOver c :=
  nativeAffinePresentations_common_eq j M i l b c q r hq hr a d had

include hq hr in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentations_pullback_eq :
    pullback.fst j l ≫ q ≫ basisGluedChartOver b =
      pullback.snd j l ≫ r ≫ basisGluedChartOver c :=
  nativeAffinePresentations_pullback_eq j M i l b c q r hq hr

include hq hr in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentations_common_scheme_eq {Y : Scheme.{u}}
    (a : Y ⟶ (NaiveOrthogonal.affineTest (A := K) R).left)
    (d : Y ⟶ (NaiveOrthogonal.affineTest (A := K) S).left)
    (had : a ≫ j.left = d ≫ l.left) :
    a ≫ q.left ≫ basisGluedChart b = d ≫ r.left ≫ basisGluedChart c :=
  nativeAffinePresentations_common_scheme_eq j M i l b c q r hq hr a d had

include hq hr in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffinePresentations_scheme_pullback_eq :
    pullback.fst j.left l.left ≫ q.left ≫ basisGluedChart b =
      pullback.snd j.left l.left ≫ r.left ≫ basisGluedChart c :=
  nativeAffinePresentations_scheme_pullback_eq j M i l b c q r hq hr
variable (α : Type u) (Rα : α → CommAlgCat K)
  (jα : ∀ a, NaiveOrthogonal.affineTest (A := K) (Rα a) ⟶ X)
  (hjα : ∀ a, IsOpenImmersion (jα a).left)
  (joint : ∀ x : X.left, ∃ a, ∃ y, (jα a).left y = x)
  (bα : ∀ a, Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (qα : ∀ a, NaiveOrthogonal.affineTest (A := K) (Rα a) ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
  (hqα : ∀ a, AffineUniversalPresentation (Rα a) (bα a)
    ((Scheme.Modules.pullback (jα a).left).obj M) (nativeAffineFamilyInclusion (jα a) M i) (qα a))


include hqα in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
def quotientFieldAffineClassifyingMap : X.left ⟶ basisGlued (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) :=
  nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffineClassifyingMap_restrict (a : α) :
    (jα a).left ≫ nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα =
      (qα a).left ≫ basisGluedChart (bα a) :=
  nativeAffineClassifyingMap_restrict M i α Rα jα hjα joint bα qα hqα a

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffineClassifyingMap_unique
    (v : X.left ⟶ basisGlued (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (hv : ∀ a, (jα a).left ≫ v = (qα a).left ≫ basisGluedChart (bα a)) :
    v = nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα :=
  nativeAffineClassifyingMap_unique M i α Rα jα hjα joint bα qα hqα v hv

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffineClassifyingMap_base :
    nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα ≫
      basisGluedBase (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) = X.hom :=
  nativeAffineClassifyingMap_base M i α Rα jα hjα joint bα qα hqα

/-- Same family, every W/ranks/all bases and Scheme tests. -/
def quotientFieldAffineClassifyingOver : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))) :=
  nativeAffineClassifyingOver M i α Rα jα hjα joint bα qα hqα

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldAffineClassifyingOver_restrict (a : α) :
    jα a ≫ nativeAffineClassifyingOver M i α Rα jα hjα joint bα qα hqα =
      qα a ≫ basisGluedChartOver (bα a) :=
  nativeAffineClassifyingOver_restrict M i α Rα jα hjα joint bα qα hqα a

include b in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldFamily_exists_classifyingMap (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) :
    ∃ v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))),
      ∀ x : X.left, ∃ (R : CommAlgCat K) (a : NaiveOrthogonal.affineTest (A := K) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W)))),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ v = q ≫ basisGluedChartOver c :=
  nativeFamily_exists_classifyingMap M i b hs

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldFamily_classifyingMap_unique
    (v w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (hv : ∀ x : X.left, ∃ (R : CommAlgCat K) (a : NaiveOrthogonal.affineTest (A := K) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W)))),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ v = q ≫ basisGluedChartOver c)
    (hw : ∀ x : X.left, ∃ (R : CommAlgCat K) (a : NaiveOrthogonal.affineTest (A := K) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W)))),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ w = q ≫ basisGluedChartOver c) : v = w :=
  nativeFamily_classifyingMap_unique M i v w hv hw

include b in

/-- Same family, every W/ranks/all bases and Scheme tests. -/
theorem quotientFieldFamily_existsUnique_classifyingMap (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) :
    ∃! v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))),
      ∀ x : X.left, ∃ (R : CommAlgCat K) (a : NaiveOrthogonal.affineTest (A := K) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W)))),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ v = q ≫ basisGluedChartOver c :=
  nativeFamily_existsUnique_classifyingMap M i b hs

end LocalDensityMass.BasedLattice
