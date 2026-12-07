import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphAtlasQuotient
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGraphFamily

/-! Affine pivot-family classification for every rank and basis. -/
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
  [IsIso (i ≫ graphSheafRetraction b R)]

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
def quotientFieldAffineFamilyMatrix : Matrix (Fin (Module.finrank K (complement W))) (Fin (Module.finrank K W)) R :=
  affineFamilyMatrix b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
def quotientFieldAffineFamilySourceIso : M ≅ graphSheaf (I := (Fin (Module.finrank K W))) R :=
  affineFamilySourceIso b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamilySourceIso_hom_inclusion :
    (affineFamilySourceIso b R M i).hom ≫
      graphSheafInclusion b R (affineFamilyMatrix b R M i) = i :=
  affineFamilySourceIso_hom_inclusion b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamilySourceIso_inv_inclusion :
    (affineFamilySourceIso b R M i).inv ≫ i =
      graphSheafInclusion b R (affineFamilyMatrix b R M i) :=
  affineFamilySourceIso_inv_inclusion b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamily_existsUnique :
    ∃! A : Matrix (Fin (Module.finrank K (complement W))) (Fin (Module.finrank K W)) R, ∃ e : M ≅ graphSheaf (I := (Fin (Module.finrank K W))) R,
      e.hom ≫ graphSheafInclusion b R A = i :=
  affineFamily_existsUnique b R M i

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamily_pivot_iff :
    IsIso (i ≫ graphSheafRetraction b R) ↔
      ∃! A : Matrix (Fin (Module.finrank K (complement W))) (Fin (Module.finrank K W)) R, ∃ e : M ≅ graphSheaf (I := (Fin (Module.finrank K W))) R,
        e.hom ≫ graphSheafInclusion b R A = i :=
  affineFamily_pivot_iff b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamilySourceIso_pullback_inclusion {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    ((Scheme.Modules.pullback f).mapIso (affineFamilySourceIso b R M i)).hom ≫
      (Scheme.Modules.pullback f).map
        (graphSheafInclusion b R (affineFamilyMatrix b R M i)) =
      (Scheme.Modules.pullback f).map i :=
  affineFamilySourceIso_pullback_inclusion b R M i f

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
def quotientFieldAffineFamilyPoint :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))) :=
  affineFamilyPoint b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamilyPoint_coordinates :
    (coordinates (affineFamilyPoint b R M i)).map
      (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv =
      affineFamilyMatrix b R M i :=
  affineFamilyPoint_coordinates b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamilyPoint_existsUnique :
    ∃! q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))),
      ∃ e : M ≅ graphSheaf (I := (Fin (Module.finrank K W))) R,
        e.hom ≫ graphSheafInclusion b R
          ((coordinates q).map (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv) = i :=
  affineFamilyPoint_existsUnique b R M i

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
def quotientFieldAffineFamilyIsCokernel :
    IsColimit (CokernelCofork.ofπ
      (graphSheafProjection b R (affineFamilyMatrix b R M i))
      (affineFamily_quotient_zero b R M i)) :=
  affineFamilyIsCokernel b R M i

variable {Q : (Spec (CommRingCat.of R)).Modules}
  (π : carrierSheaf (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K) R ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
def quotientFieldAffineFamilyQuotientIso : Q ≅ quotientSheaf (J := (Fin (Module.finrank K (complement W)))) R :=
  affineFamilyQuotientIso b R M i π hπ hc

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamilyQuotientIso_hom_projection :
    π ≫ (affineFamilyQuotientIso b R M i π hπ hc).hom =
      graphSheafProjection b R (affineFamilyMatrix b R M i) :=
  affineFamilyQuotientIso_hom_projection b R M i π hπ hc

/-- Same own-rank affine family. The pivot Iso remains explicit. -/
theorem quotientFieldAffineFamilyQuotientIso_inv_projection :
    graphSheafProjection b R (affineFamilyMatrix b R M i) ≫
      (affineFamilyQuotientIso b R M i π hπ hc).inv = π :=
  affineFamilyQuotientIso_inv_projection b R M i π hπ hc

end LocalDensityMass.BasedLattice
