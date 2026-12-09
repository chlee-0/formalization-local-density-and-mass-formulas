import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Transport the lower unit fibre and canonical Gamma cover through
the target group isomorphism. No replacement kernel is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineExtensionTarget
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
  {Y H T : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [GrpObj T]
  (f : Y ⟶ H) (e : H ≅ T) [IsMonHom e.hom]
  (i : AdditiveGroupScheme.object k ⟶ Y)

theorem kernel (hk : IsPullback i (toUnit _) f η[H]) :
    IsPullback i (toUnit _) (f ≫ e.hom) η[T] := by
  exact hk.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) (by simp) (by simpa using (IsMonHom.one_hom e.hom).symm)

omit [GrpObj H] [GrpObj T] [IsMonHom e.hom] i in
theorem faithfullyFlat [IsAffine Y.left] [IsAffine H.left] [IsAffine T.left]
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat) :
    (NaiveOrthogonal.globalPullback (f ≫ e.hom)).toRingHom.FaithfullyFlat := by
  obtain ⟨hf,hs⟩ := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f.left).mpr hff
  letI := hf
  letI := hs
  have hf' : Flat (f ≫ e.hom).left := by
    change Flat (f.left ≫ e.hom.left)
    infer_instance
  have hs' : Surjective (f ≫ e.hom).left := by
    change Surjective (f.left ≫ e.hom.left)
    infer_instance
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hf',hs'⟩
end LocalDensityMass.AffineExtensionTarget
