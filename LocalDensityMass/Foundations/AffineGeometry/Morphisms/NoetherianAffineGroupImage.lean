import LocalDensityMass.Foundations.FiniteGroups.FiniteReducedGroupImage
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineAugmentationKernel

/-! An injective affine group coordinate image of a reduced source of finite type has
an finite Hopf piece equal to the entire target, and is faithfully flat.
No finite generation, whole-kernel stabilization or FF certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.NoetherianAffineGroupImage
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom] [_root_.IsReduced (NaiveOrthogonal.globalRing G)]
  {B : Type u} [CommRing B] [Algebra k B]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom f]
  (hf : Function.Injective (NaiveOrthogonal.affineOverHomEquiv B G f))

abbrev coordinates := NaiveOrthogonal.affineOverHomEquiv B G f
abbrev piece (s : Finset B) := AffineFiniteHopfPiece.algebra (k := k) B s
local instance pieceGroup (s : Finset B) : GrpObj (AffineEtaleReduction.affine (A := k) (piece (k := k) s)) :=
  AffineFiniteHopfPiece.group (k := k) B s

def pieceSource (s : Finset B) : G ⟶ AffineEtaleReduction.affine (A := k) (piece (k := k) s) :=
  f ≫ AffineEtaleReduction.affineMap (piece (k := k) s).val
local instance pieceSourceHom (s : Finset B) : IsMonHom (pieceSource f s) := by
  letI := AffineFiniteHopfPiece.projection_isMonHom (k := k) B s
  exact CategoryTheory.instIsMonHomComp _ _

theorem pieceSource_coordinates (s : Finset B) :
    NaiveOrthogonal.affineOverHomEquiv (piece (k := k) s) G (pieceSource f s) =
      (coordinates f).comp (piece (k := k) s).val :=
  ComponentAffine.coordinates_spec_comp _ B G f (piece (k := k) s).val

include hf in
/-- Finite pieces have injective source coefficients and therefore
reduced geometry and faithful flatness. -/
theorem piece_faithfullyFlat (s : Finset B) :
    ((coordinates f).comp (piece (k := k) s).val).toRingHom.FaithfullyFlat := by
  have hi : Function.Injective ((coordinates f).comp (piece (k := k) s).val) := hf.comp Subtype.val_injective
  letI : _root_.IsReduced (piece (k := k) s) := isReduced_of_injective _ hi
  letI := AffineFiniteHopfPiece.finiteType (k := k) B s
  have h := FiniteReducedGroupImage.coordinates_faithfullyFlat (pieceSource f s) (by
    rw [pieceSource_coordinates]
    exact hi)
  rwa [pieceSource_coordinates] at h

/-- Finite coordinate generation makes the source Noetherian. -/
theorem isNoetherianRing_globalRing : IsNoetherianRing (NaiveOrthogonal.globalRing G) := by
  letI := ComponentAffine.globalFiniteType G
  exact Algebra.FiniteType.isNoetherianRing k _

/-- Noetherianity chooses a finite Hopf piece with the same entire
unit-fibre ideal, including nilpotents. -/
theorem exists_stable_piece : ∃ s : Finset B,
    AugmentationFibre.ideal ((coordinates f).comp (piece (k := k) s).val)
      ((AffineEtaleReduction.counit (A := k) B).comp (piece (k := k) s).val) =
    AugmentationFibre.ideal (coordinates f) (AffineEtaleReduction.counit (A := k) B) := by
  letI := isNoetherianRing_globalRing (G := G)
  obtain ⟨s,_,hs⟩ := AugmentationFibre.finite_selection (coordinates f)
    (AffineEtaleReduction.counit (A := k) B)
  exact ⟨s,hs _ (AffineFiniteHopfPiece.mem_algebra_of_mem_seed (k := k) B s)⟩

include hf in
/-- Whole-test kernel stabilization and finite-piece FF force the piece inclusion ONTO the entire target. -/
theorem exists_surjective_piece : ∃ s : Finset B, Function.Surjective (piece (k := k) s).val := by
  obtain ⟨s,hs⟩ := exists_stable_piece f
  refine ⟨s,AffineKernelRelation.inclusion_surjective (pieceSource f s) f (piece (k := k) s).val
    (coordinates f) hf (pieceSource_coordinates f s) rfl (piece_faithfullyFlat f hf s) ?_⟩
  intro X p hp
  have he : AffineAugmentationKernel.ideal (pieceSource f s) = AffineAugmentationKernel.ideal f := by
    unfold AffineAugmentationKernel.ideal AffineAugmentationKernel.coordinates
    rw [pieceSource_coordinates,AffineFiniteHopfPiece.extracted_counit]
    exact hs
  rw [← AffineAugmentationKernel.point_iff f X p,← he,AffineAugmentationKernel.point_iff]
  exact hp

include hf in
/-- Finite type and faithful flatness are derived, not target premises. -/
theorem finiteType_and_faithfullyFlat :
    Algebra.FiniteType k B ∧ (coordinates f).toRingHom.FaithfullyFlat := by
  obtain ⟨s,hs⟩ := exists_surjective_piece f hf
  letI := AffineFiniteHopfPiece.finiteType (k := k) B s
  exact ⟨Algebra.FiniteType.of_surjective _ hs,
    FaithfulAffineEqualizer.of_bijective_intermediate (piece (k := k) s).val (coordinates f)
      ⟨Subtype.val_injective,hs⟩ (piece_faithfullyFlat f hf s)⟩

end LocalDensityMass.NoetherianAffineGroupImage
