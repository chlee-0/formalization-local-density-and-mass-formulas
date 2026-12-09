import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Geometry.Residual.ResidualSchemeSurjectivity

/-! Phi global coordinates and every field tensor map.
True group/scalar squares and scheme surjectivity are retained. General
flatness is reduced to the same receiving coordinate map, not assumed proved. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFieldFlat
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
variable {X Y : Over (NaiveOrthogonal.Base (A := k))} [GrpObj X] [GrpObj Y]

/-- Whole source and target translations commute with the same true group map. -/
theorem translation_square (f : X ⟶ Y) [IsMonHom f] (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ X) :
    (GrpObj.mulRight g).hom ≫ f = f ≫ (GrpObj.mulRight (g ≫ f)).hom := by
  rw [GrpObj.mulRight_hom,GrpObj.mulRight_hom,Category.assoc,IsMonHom.mul_hom]
  simp only [CartesianMonoidalCategory.lift_map_assoc,CartesianMonoidalCategory.comp_lift_assoc,
    Category.id_comp,Category.comp_id,CartesianMonoidalCategory.comp_toUnit_assoc,Category.assoc]
end LocalDensityMass.AffineFieldFlat

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The entire global coordinate hom, with κ scalars. -/
def residualProductCoordinateMap :
    NaiveOrthogonal.globalRing (L.residualProductTarget D) →ₐ[κ]
      NaiveOrthogonal.globalRing (L.componentResidueObject D m) :=
  NaiveOrthogonal.globalPullback (L.residualProductMap D m hm)

theorem residualProductCoordinateMap_square :
    letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
    letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left := (L.componentResidue_geometry D m).1
    letI := (L.residualProduct_geometry D).1
    (ComponentAffine.globalIso (L.componentResidueObject D m)).hom ≫
      AffineEtaleReduction.affineMap (L.residualProductCoordinateMap D m hm) =
        L.residualProductMap D m hm ≫ (ComponentAffine.globalIso (L.residualProductTarget D)).hom := by
  letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
  letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left := (L.componentResidue_geometry D m).1
  letI := (L.residualProduct_geometry D).1
  exact AffineFieldFlat.coordinate_square (L.residualProductMap D m hm)

/-- Flatness is the sole remaining faithful-flatness obligation for same phi. -/
theorem residualProduct_faithfullyFlat_iff_flat :
    (L.residualProductMap D m hm).left.appTop.hom.FaithfullyFlat ↔
      Flat (L.residualProductMap D m hm).left := by
  letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
  letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left := (L.componentResidue_geometry D m).1
  letI := (L.residualProduct_geometry D).1
  letI := L.residualProduct_scheme_surjective D m hm
  exact AffineFieldFlat.faithfullyFlat_iff_flat (L.residualProductMap D m hm)

variable (K : Type u) [Field K] [Algebra κ K]
local instance rightSource : Algebra K (NaiveOrthogonal.globalRing (L.componentResidueObject D m) ⊗[κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance rightTarget : Algebra K (NaiveOrthogonal.globalRing (L.residualProductTarget D) ⊗[κ] K) :=
  Algebra.TensorProduct.rightAlgebra

def residualProductFieldCoordinateMap :
    NaiveOrthogonal.globalRing (L.residualProductTarget D) ⊗[κ] K →ₐ[K]
      NaiveOrthogonal.globalRing (L.componentResidueObject D m) ⊗[κ] K :=
  ComponentAffineField.coordinateMap K (L.residualProductCoordinateMap D m hm)

theorem residualProductFieldCoordinateMap_tmul
    (b : NaiveOrthogonal.globalRing (L.residualProductTarget D)) (a : K) :
    L.residualProductFieldCoordinateMap D m hm K (b ⊗ₜ[κ] a) =
      L.residualProductCoordinateMap D m hm b ⊗ₜ[κ] a := rfl

/-- All-prime surjectivity over every field, without closed/algebraic/finite K. -/
theorem residualProductFieldMap_surjective :
    Surjective (AffineEtaleReduction.affineMap (L.residualProductFieldCoordinateMap D m hm K)).left := by
  letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
  letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left := (L.componentResidue_geometry D m).1
  letI := (L.residualProduct_geometry D).1
  letI := L.residualProduct_scheme_surjective D m hm
  letI : Surjective (AffineEtaleReduction.affineMap (L.residualProductCoordinateMap D m hm)).left :=
    AffineFieldFlat.coordinate_surjective (L.residualProductMap D m hm)
  exact ComponentAffineField.coordinateMap_surjective K (L.residualProductCoordinateMap D m hm)

/-- Exact receiving flatness reflects to same phi and conversely. -/
theorem residualProductFieldMap_flat_iff :
    Flat (AffineEtaleReduction.affineMap (L.residualProductFieldCoordinateMap D m hm K)).left ↔
      Flat (L.residualProductMap D m hm).left := by
  letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
  letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left := (L.componentResidue_geometry D m).1
  letI := (L.residualProduct_geometry D).1
  exact AffineFieldFlat.scalar_flat_iff (L.residualProductMap D m hm) K

/-- The literal cartesian base change, not a replacement model, reflects flatness. -/
theorem residualProductPullback_flat_iff :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.residualProductMap D m hm)).left ↔ Flat (L.residualProductMap D m hm).left := by
  letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
  letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left := (L.componentResidue_geometry D m).1
  letI := (L.residualProduct_geometry D).1
  exact (AffineFieldFlat.field_flat_iff_coordinate (L.residualProductMap D m hm) K).trans
    (AffineFieldFlat.scalar_flat_iff (L.residualProductMap D m hm) K)

/-- Source-TARGET groups and same hom survive field pullback. -/
theorem residualProductPullback_isMonHom :
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    letI := Functor.grpObjObj (F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))
      (G := L.componentResidueObject D m)
    letI := Functor.grpObjObj (F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))
      (G := L.residualProductTarget D)
    IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.residualProductMap D m hm)) := by
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualProductMap_isMonHom D m hm
  exact Functor.map.instIsMonHom (F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)) _ _ _

end LocalDensityMass.BasedLattice
