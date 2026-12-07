import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! Finite type of the same global algebra, from its affine
structure morphism. Shared with closed-point lifting and unit-fibre dimension. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [Field k] (E : Over (Spec (CommRingCat.of k)))

/-- Whole Γ algebra is finite type, derived from the literal structure morphism. -/
theorem globalFiniteType [IsAffine E.left] [LocallyOfFiniteType E.hom] :
    Algebra.FiniteType k (NaiveOrthogonal.globalRing E) := by
  letI : IsAffine ((𝟭 Scheme).obj E.left) := inferInstanceAs (IsAffine E.left)
  letI : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of k))).obj E.right) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  have h : E.hom.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  have hi := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective
  apply RingHom.finiteType_algebraMap.mp
  change (NaiveOrthogonal.globalHomEquiv E.left (.of k) E.hom).hom.FiniteType
  rw [NaiveOrthogonal.globalHomEquiv_eq]
  exact h.comp hi

end LocalDensityMass.ComponentAffine
