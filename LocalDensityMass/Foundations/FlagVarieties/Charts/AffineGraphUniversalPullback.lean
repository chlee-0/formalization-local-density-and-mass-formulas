import LocalDensityMass.Foundations.FlagVarieties.Charts.AffineGraphFamily
import LocalDensityMass.Foundations.FlatDescent.AffineGraphUniversalPullback

/-! Exact affine universal pullback for every rank and basis. -/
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
  (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K
    (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
def quotientFieldAffineAtlasGraphIso :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasKernelSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) ≅ graphSheaf (I := (Fin (Module.finrank K W))) R :=
  affineAtlasGraphIso R b q

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
def quotientFieldAffineAtlasCarrierIso :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasCarrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) ≅ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R :=
  affineAtlasCarrierIso R b q

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
def quotientFieldAffineAtlasQuotientIso :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasQuotientSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) ≅ quotientSheaf (J := (Fin (Module.finrank K (complement W)))) R :=
  affineAtlasQuotientIso R b q

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineAtlasGraphIso_inclusion :
    (affineAtlasGraphIso R b q).hom ≫ graphSheafInclusion b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R)) =
      (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map atlasKernelInclusion ≫
        (affineAtlasCarrierIso R b q).hom :=
  affineAtlasGraphIso_inclusion R b q

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineAtlasQuotientIso_projection :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map atlasQuotientProjection ≫
        (affineAtlasQuotientIso R b q).hom =
      (affineAtlasCarrierIso R b q).hom ≫ graphSheafProjection b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R)) :=
  affineAtlasQuotientIso_projection R b q

variable (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K) R)
  [IsIso (i ≫ graphSheafRetraction b R)]

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineFamilyPoint_matrix :
    (coordinates (affineFamilyPoint b R M i)).map (NaiveOrthogonal.affineGlobalEquiv (A := K) R) =
      affineFamilyMatrix b R M i :=
  affineFamilyPoint_matrix R b M i

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
def quotientFieldAffineFamilyUniversalSourceIso :
    M ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasKernelSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :=
  affineFamilyUniversalSourceIso R b M i

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineFamilyUniversalSourceIso_inclusion :
    (affineFamilyUniversalSourceIso R b M i).hom ≫
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasKernelInclusion ≫ (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).hom = i :=
  affineFamilyUniversalSourceIso_inclusion R b M i

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineFamilyUniversalSourceIso_inv_inclusion :
    (affineFamilyUniversalSourceIso R b M i).inv ≫ i =
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasKernelInclusion ≫ (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).hom :=
  affineFamilyUniversalSourceIso_inv_inclusion R b M i

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineFamilyUniversalSourceIso_pullback_inclusion {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    ((Scheme.Modules.pullback f).mapIso (affineFamilyUniversalSourceIso R b M i)).hom ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasKernelInclusion) ≫
      ((Scheme.Modules.pullback f).mapIso
        (affineAtlasCarrierIso R b (affineFamilyPoint b R M i))).hom =
      (Scheme.Modules.pullback f).map i :=
  affineFamilyUniversalSourceIso_pullback_inclusion R b M i f

variable {Q : (Spec (CommRingCat.of R)).Modules}
  (π : carrierSheaf (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K) R ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
def quotientFieldAffineFamilyUniversalQuotientIso :
    Q ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasQuotientSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W))))) :=
  affineFamilyUniversalQuotientIso R b M i π hπ hc

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineFamilyUniversalQuotientIso_projection :
    π ≫ (affineFamilyUniversalQuotientIso R b M i π hπ hc).hom =
      (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
        (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasQuotientProjection :=
  affineFamilyUniversalQuotientIso_projection R b M i π hπ hc

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineFamilyUniversalQuotientIso_inv_projection :
    (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasQuotientProjection ≫
      (affineFamilyUniversalQuotientIso R b M i π hπ hc).inv = π :=
  affineFamilyUniversalQuotientIso_inv_projection R b M i π hπ hc

/-- Same every W/ranks/all bases, retaining the explicit affine hypotheses. -/
theorem quotientFieldAffineFamilyUniversalQuotientIso_pullback_projection {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    (Scheme.Modules.pullback f).map π ≫
      ((Scheme.Modules.pullback f).mapIso
        (affineFamilyUniversalQuotientIso R b M i π hπ hc)).hom =
      ((Scheme.Modules.pullback f).mapIso
        (affineAtlasCarrierIso R b (affineFamilyPoint b R M i))).inv ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasQuotientProjection) :=
  affineFamilyUniversalQuotientIso_pullback_projection R b M i π hπ hc f

end LocalDensityMass.BasedLattice
