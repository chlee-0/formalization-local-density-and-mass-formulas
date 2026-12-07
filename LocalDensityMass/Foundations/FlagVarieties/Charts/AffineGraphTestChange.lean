import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineGraphClassification
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGraphTestChange

/-! Affine test compatibility for every rank and basis. -/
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
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (f : NaiveOrthogonal.affineTest (A := K) S ⟶ NaiveOrthogonal.affineTest (A := K) R)
  (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K
    (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineTestGraphIso_inclusion :
    (Scheme.Modules.pullback f.left).map (graphSheafInclusion b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R))) ≫
      (affineTestCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) f).hom = (affineTestGraphIso (I := (Fin (Module.finrank K W))) f).hom ≫
        graphSheafInclusion b S
          ((coordinates (f ≫ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := K) S)) :=
  affineTestGraphIso_inclusion f b q

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineTestQuotientIso_projection :
    (Scheme.Modules.pullback f.left).map (graphSheafProjection b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R))) ≫
      (affineTestQuotientIso (J := (Fin (Module.finrank K (complement W)))) f).hom = (affineTestCarrierIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) f).hom ≫
        graphSheafProjection b S
          ((coordinates (f ≫ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := K) S)) :=
  affineTestQuotientIso_projection f b q

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineChartMatrix_precompose :
    (coordinates (f ≫ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := K) S) =
      ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R)).map
        (AffineEtaleReduction.coordinates R f) :=
  affineChartMatrix_precompose f q

variable (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K) R)
  [IsIso (i ≫ graphSheafRetraction b R)]

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilySourceIso_chart_inclusion :
    (affineFamilySourceIso b R M i).hom ≫ graphSheafInclusion b R
      ((coordinates (affineFamilyPoint b R M i)).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R)) = i :=
  affineFamilySourceIso_chart_inclusion b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
def quotientFieldAffineFamilyTestSourceIso :
    (Scheme.Modules.pullback f.left).obj M ≅ graphSheaf (I := (Fin (Module.finrank K W))) S :=
  affineFamilyTestSourceIso f b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilyTestSourceIso_inclusion :
    (affineFamilyTestSourceIso f b M i).hom ≫ graphSheafInclusion b S
        ((coordinates (f ≫ affineFamilyPoint b R M i)).map (NaiveOrthogonal.affineGlobalEquiv (A := K) S)) =
      affineFamilyTestInclusion f M i :=
  affineFamilyTestSourceIso_inclusion f b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilyTest_pivot :
    IsIso (affineFamilyTestInclusion f M i ≫ graphSheafRetraction b S) :=
  affineFamilyTest_pivot f b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
def quotientFieldAffineFamilyTestMatrix : Matrix (Fin (Module.finrank K (complement W))) (Fin (Module.finrank K W)) S :=
  affineFamilyTestMatrix f b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
def quotientFieldAffineFamilyTestPoint : NaiveOrthogonal.affineTest (A := K) S ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))) :=
  affineFamilyTestPoint f b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilyPoint_testChange :
    affineFamilyTestPoint f b M i = f ≫ affineFamilyPoint b R M i :=
  affineFamilyPoint_testChange f b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilyTestMatrix_eq :
    affineFamilyTestMatrix f b M i = (affineFamilyMatrix b R M i).map
      (AffineEtaleReduction.coordinates R f) :=
  affineFamilyTestMatrix_eq f b M i

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilyPoint_algebra_testChange (a : R →ₐ[K] S) :
    affineFamilyTestPoint (AffineEtaleReduction.affineMap a) b M i =
      AffineEtaleReduction.affineMap a ≫ affineFamilyPoint b R M i :=
  affineFamilyPoint_algebra_testChange b M i a

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilyTestMatrix_algebra (a : R →ₐ[K] S) :
    affineFamilyTestMatrix (AffineEtaleReduction.affineMap a) b M i =
      (affineFamilyMatrix b R M i).map a :=
  affineFamilyTestMatrix_algebra b M i a

/-- Same every W/ranks/all bases, affine Scheme test. -/
theorem quotientFieldAffineFamilyPoint_glued_testChange :
    (affineFamilyTestPoint f b M i).left ≫ basisGluedChart b =
      f.left ≫ ((affineFamilyPoint b R M i).left ≫ basisGluedChart b) :=
  affineFamilyPoint_glued_testChange f b M i

end LocalDensityMass.BasedLattice
