import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineGraphUniversalPullback
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGraphClassification

/-! Exact affine chart classification for every rank and basis. -/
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
variable (b : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
  K (L.quotientFieldBorelLineIndex D m hm K → K))
  (R : Type u) [CommRing R] [Algebra K R]
  (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K) R)

/-- Same every W/ranks/all bases and family diagram. -/
def quotientFieldAffineUniversalPresentation (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W)))) : Prop :=
  AffineUniversalPresentation R b M i q

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineUniversalPresentation_graph
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (h : AffineUniversalPresentation R b M i q) :
    ∃ e : M ≅ graphSheaf (I := (Fin (Module.finrank K W))) R,
      e.hom ≫ graphSheafInclusion b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R)) = i :=
  affineUniversalPresentation_graph R b M i q h

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineUniversalPresentation_pivot
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (h : AffineUniversalPresentation R b M i q) : IsIso (i ≫ graphSheafRetraction b R) :=
  affineUniversalPresentation_pivot R b M i q h

variable [IsIso (i ≫ graphSheafRetraction b R)]

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyPoint_presentation :
    AffineUniversalPresentation R b M i (affineFamilyPoint b R M i) :=
  affineFamilyPoint_presentation R b M i

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyPoint_unique_presentation
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (h : AffineUniversalPresentation R b M i q) : q = affineFamilyPoint b R M i :=
  affineFamilyPoint_unique_presentation R b M i q h

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyPoint_existsUnique_presentation :
    ∃! q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
      AffineUniversalPresentation R b M i q :=
  affineFamilyPoint_existsUnique_presentation R b M i

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamily_pivot_iff_universal :
    IsIso (i ≫ graphSheafRetraction b R) ↔
      ∃! q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
        AffineUniversalPresentation R b M i q :=
  affineFamily_pivot_iff_universal R b M i

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyPoint_glued_unique
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (h : AffineUniversalPresentation R b M i q) :
    q.left ≫ basisGluedChart b = (affineFamilyPoint b R M i).left ≫ basisGluedChart b :=
  affineFamilyPoint_glued_unique R b M i q h

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineUniversalPresentation_source_unique
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (e e' : M ≅ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasKernelSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))))
    (he : e.hom ≫ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map
      atlasKernelInclusion ≫ (affineAtlasCarrierIso R b q).hom = i)
    (he' : e'.hom ≫ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map
      atlasKernelInclusion ≫ (affineAtlasCarrierIso R b q).hom = i) : e = e' :=
  affineUniversalPresentation_source_unique R b M i q e e' he he'

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyUniversalSourceIso_existsUnique :
    ∃! e : M ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasKernelSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))),
      e.hom ≫ (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasKernelInclusion ≫ (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).hom = i :=
  affineFamilyUniversalSourceIso_existsUnique R b M i

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineUniversalPresentation_iso_transport
    (N : (Spec (CommRingCat.of R)).Modules) (j : N ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R)
    (e : M ≅ N) (he : e.hom ≫ j = i)
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (h : AffineUniversalPresentation R b N j q) : AffineUniversalPresentation R b M i q :=
  affineUniversalPresentation_iso_transport R b M i N j e he q h

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyPoint_iso_invariant
    (N : (Spec (CommRingCat.of R)).Modules) (j : N ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R)
    [IsIso (j ≫ graphSheafRetraction b R)] (e : M ≅ N) (he : e.hom ≫ j = i) :
    affineFamilyPoint b R N j = affineFamilyPoint b R M i :=
  affineFamilyPoint_iso_invariant R b M i N j e he

variable {Q : (Spec (CommRingCat.of R)).Modules}
  (π : carrierSheaf (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K) R ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyUniversalQuotientIso_unique
    (e : Q ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasQuotientSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))))
    (he : π ≫ e.hom = (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasQuotientProjection) : e = affineFamilyUniversalQuotientIso R b M i π hπ hc :=
  affineFamilyUniversalQuotientIso_unique R b M i π hπ hc e he

include hπ hc in
/-- Same every W/ranks/all bases and family diagram. -/
theorem quotientFieldAffineFamilyUniversalQuotientIso_existsUnique :
    ∃! e : Q ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasQuotientSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))),
      π ≫ e.hom = (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
        (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasQuotientProjection :=
  affineFamilyUniversalQuotientIso_existsUnique R b M i π hπ hc

end LocalDensityMass.BasedLattice
