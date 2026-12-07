import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineGraphTestChange
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineGraphCrossChart

/-! Affine cross-chart compatibility for every rank and basis. -/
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
variable (b c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
  K (L.quotientFieldBorelLineIndex D m hm K → K))
  {R : Type u} [CommRing R] [Algebra K R]
  (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K) R)
  (q r : NaiveOrthogonal.affineTest (A := K) R ⟶ object K
    (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
  (hb : AffineUniversalPresentation R b M i q)
  (hc : AffineUniversalPresentation R c M i r)

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_cross_family :
    scalarGraph b (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := K) R)) (coordinates q) =
      scalarGraph c (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := K) R)) (coordinates r) :=
  affineUniversalPresentation_cross_family R b c M i q r hb hc

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
def quotientFieldAffineUniversalPresentationOverlap :
    NaiveOrthogonal.affineTest (A := K) R ⟶ overlapObject (basisMatrix b c) :=
  affineUniversalPresentation_overlap R b c M i q r hb hc

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_overlap_source :
    affineUniversalPresentation_overlap R b c M i q r hb hc ≫ overlapInclusion (basisMatrix b c) = q :=
  affineUniversalPresentation_overlap_source R b c M i q r hb hc

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_overlap_target :
    affineUniversalPresentation_overlap R b c M i q r hb hc ≫ overlapSender (basisMatrix b c) = r :=
  affineUniversalPresentation_overlap_target R b c M i q r hb hc

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_overlap_unique
    (z : NaiveOrthogonal.affineTest (A := K) R ⟶ overlapObject (basisMatrix b c))
    (hz : z ≫ overlapInclusion (basisMatrix b c) = q)
    (hr : z ≫ overlapSender (basisMatrix b c) = r) :
    z = affineUniversalPresentation_overlap R b c M i q r hb hc :=
  affineUniversalPresentation_overlap_unique R b c M i q r hb hc z hz hr

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_cross_glued :
    q ≫ basisGluedChartOver b = r ≫ basisGluedChartOver c :=
  affineUniversalPresentation_cross_glued R b c M i q r hb hc

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_cross_glued_left :
    q.left ≫ basisGluedChart b = r.left ≫ basisGluedChart c :=
  affineUniversalPresentation_cross_glued_left R b c M i q r hb hc

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_cross_pivot_unit :
    IsUnit (pivot ((basisMatrix b c).map
      (algebraMap K (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := K) R))))
      (coordinates q)).det :=
  affineUniversalPresentation_cross_pivot_unit R b c M i q r hb hc

include hb hc in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_overlap_existsUnique :
    ∃! z : NaiveOrthogonal.affineTest (A := K) R ⟶ overlapObject (basisMatrix b c),
      z ≫ overlapInclusion (basisMatrix b c) = q ∧
        z ≫ overlapSender (basisMatrix b c) = r :=
  affineUniversalPresentation_overlap_existsUnique R b c M i q r hb hc

include hb in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineUniversalPresentation_cross_iso
    (N : (Spec (CommRingCat.of R)).Modules)
    (j : N ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R) (e : M ≅ N)
    (he : e.hom ≫ j = i) (hd : AffineUniversalPresentation R c N j r) :
    q ≫ basisGluedChartOver b = r ≫ basisGluedChartOver c :=
  affineUniversalPresentation_cross_iso R b c M i q r hb N j e he hd

variable [IsIso (i ≫ graphSheafRetraction b R)] [IsIso (i ≫ graphSheafRetraction c R)]

/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineFamilyPoint_cross_glued :
    affineFamilyPoint b R M i ≫ basisGluedChartOver b =
      affineFamilyPoint c R M i ≫ basisGluedChartOver c :=
  affineFamilyPoint_cross_glued R b c M i

/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineFamilyPoint_cross_glued_left :
    (affineFamilyPoint b R M i).left ≫ basisGluedChart b =
      (affineFamilyPoint c R M i).left ≫ basisGluedChart c :=
  affineFamilyPoint_cross_glued_left R b c M i

omit [IsIso (i ≫ graphSheafRetraction c R)] in
/-- Same every W/ranks/all bases, cross-chart diagrams. -/
theorem quotientFieldAffineFamilyPoint_cross_iso
    (N : (Spec (CommRingCat.of R)).Modules)
    (j : N ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R)
    [IsIso (j ≫ graphSheafRetraction c R)] (e : M ≅ N) (he : e.hom ≫ j = i) :
    affineFamilyPoint b R M i ≫ basisGluedChartOver b =
      affineFamilyPoint c R N j ≫ basisGluedChartOver c :=
  affineFamilyPoint_cross_iso R b c M i N j e he

end LocalDensityMass.BasedLattice
