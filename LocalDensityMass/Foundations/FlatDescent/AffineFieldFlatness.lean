import LocalDensityMass.Foundations.FlatDescent.FieldTensorFlatDescent
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic

/-! The exact global coordinate map of an affine scheme morphism and its field tensor map retain the scheme square and reflect flatness. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineFieldFlat
universe u
variable {k : Type u} [Field k]
variable {X Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine X.left] [IsAffine Y.left]
variable (f : X ⟶ Y)

theorem coordinate_flat_iff :
    Flat (AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback f)).left ↔ Flat f.left := by
  letI : MorphismProperty.RespectsIso (@Flat.{u}) :=
    MorphismProperty.RespectsIso.mk _
      (fun e g hg => by letI := hg; exact inferInstanceAs (Flat (e.hom ≫ g)))
      (fun e g hg => by letI := hg; exact inferInstanceAs (Flat (g ≫ e.hom)))
  rw [coordinate_expression]
  change Flat (_ ≫ _ ≫ _) ↔ _
  rw [MorphismProperty.cancel_left_of_respectsIso @Flat,
    MorphismProperty.cancel_right_of_respectsIso @Flat]

def coordinateGroup (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [GrpObj E] :
    GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)) :=
  GrpObj.ofIso (ComponentAffine.globalIso E)

theorem coordinate_isMonHom [GrpObj X] [GrpObj Y] [IsMonHom f] :
    letI := coordinateGroup X
    letI := coordinateGroup Y
    IsMonHom (AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback f)) := by
  letI := coordinateGroup X
  letI := coordinateGroup Y
  letI : IsMonHom (ComponentAffine.globalIso X).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (ComponentAffine.globalIso X).inv := CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom (ComponentAffine.globalIso Y).hom := CategoryTheory.isMonHom_ofIso _
  rw [coordinate_expression]
  exact CategoryTheory.instIsMonHomComp _ _

variable (K : Type u) [Field K] [Algebra k K]
local instance rightX : Algebra K (NaiveOrthogonal.globalRing X ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance rightY : Algebra K (NaiveOrthogonal.globalRing Y ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- Cartesian field fibre of the affine scheme, with right scalars. -/
def fieldIso (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] :
    letI : Algebra K (NaiveOrthogonal.globalRing E ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E ≅
      AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing E ⊗[k] K) := by
  letI : Algebra K (NaiveOrthogonal.globalRing E ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  exact ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).mapIso
    (ComponentAffine.globalIso E)).trans (GroupFiberNeighborhood.tensorOverIso (A := k)
      (NaiveOrthogonal.globalRing E) K)

theorem fieldIso_square :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f) ≫
      (fieldIso K Y).hom = (fieldIso K X).hom ≫ AffineEtaleReduction.affineMap
        (ComponentAffineField.coordinateMap K (NaiveOrthogonal.globalPullback f)) := by
  let F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
  dsimp only [fieldIso,Iso.trans_hom,Functor.mapIso_hom]
  rw [← Category.assoc,← F.map_comp,← coordinate_square, F.map_comp,Category.assoc,
    ComponentAffineField.tensorIso_natural]
  exact (Category.assoc _ _ _).symm

/-- Flatness of the literal cartesian fibre is the same receiving coordinate flatness. -/
theorem field_flat_iff_coordinate :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left ↔
      Flat (AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap K
        (NaiveOrthogonal.globalPullback f))).left := by
  have h : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f) =
      (fieldIso K X).hom ≫ AffineEtaleReduction.affineMap
        (ComponentAffineField.coordinateMap K (NaiveOrthogonal.globalPullback f)) ≫ (fieldIso K Y).inv := by
    rw [← Category.assoc,← fieldIso_square,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  letI : MorphismProperty.RespectsIso (@Flat.{u}) :=
    MorphismProperty.RespectsIso.mk _
      (fun e g hg => by letI := hg; exact inferInstanceAs (Flat (e.hom ≫ g)))
      (fun e g hg => by letI := hg; exact inferInstanceAs (Flat (g ≫ e.hom)))
  rw [h]
  change Flat (_ ≫ _ ≫ _) ↔ _
  rw [MorphismProperty.cancel_left_of_respectsIso @Flat,
    MorphismProperty.cancel_right_of_respectsIso @Flat]

/-- ANY field scalar change reflects flatness of the same morphism. -/
theorem scalar_flat_iff :
    Flat (AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap K
      (NaiveOrthogonal.globalPullback f))).left ↔ Flat f.left := by
  constructor
  · intro hf
    apply (coordinate_flat_iff f).mp
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    let φ := NaiveOrthogonal.globalPullback f
    letI := φ.toAlgebra
    letI := (ComponentAffineField.coordinateMap K φ).toAlgebra
    have ht : Module.Flat (NaiveOrthogonal.globalRing Y ⊗[k] K)
        (NaiveOrthogonal.globalRing X ⊗[k] K) :=
      (HasRingHomProperty.Spec_iff (P := @Flat)).mp hf
    exact FieldTensorFlat.reflects_flat K φ ht
  · intro hf
    letI := (coordinate_flat_iff f).mpr hf
    exact ComponentAffineField.coordinateMap_flat K (NaiveOrthogonal.globalPullback f)

/-- Scheme surjectivity supplies precisely the remaining faithful factor. -/
theorem faithfullyFlat_iff_flat [Surjective f.left] :
    f.left.appTop.hom.FaithfullyFlat ↔ Flat f.left := by
  rw [← Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine]
  exact ⟨And.left,fun hf => ⟨hf,inferInstance⟩⟩

end LocalDensityMass.AffineFieldFlat
