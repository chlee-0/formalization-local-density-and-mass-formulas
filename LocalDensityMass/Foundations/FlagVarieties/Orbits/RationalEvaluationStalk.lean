import LocalDensityMass.Foundations.FlagVarieties.Orbits.AffineRationalEvaluation
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.UnitFibreScheme

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u

namespace LocalDensityMass.AffineRationalFibre
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

variable (X : Over (NaiveOrthogonal.Base (A := k))) [IsAffine X.left]
  (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ X)

/-- The actual point is exactly the prime defined by the original evaluation kernel. -/
theorem gammaPoint : X.left.isoSpec.hom (a.left (UnitFibreScheme.fieldPoint (k := k))) =
    (⟨RationalIdentity.pointIdeal (evaluation X a), inferInstance⟩ :
      PrimeSpectrum (NaiveOrthogonal.globalRing X)) := by
  have h := congrArg (fun z : Spec (CommRingCat.of k) ⟶
    Spec (CommRingCat.of (NaiveOrthogonal.globalRing X)) =>
      z (UnitFibreScheme.fieldPoint (k := k))) (evaluation_spec X a)
  have hp : Spec.map (CommRingCat.ofHom (evaluation X a).toRingHom)
      (UnitFibreScheme.fieldPoint (k := k)) =
      (⟨RationalIdentity.pointIdeal (evaluation X a), inferInstance⟩ :
        PrimeSpectrum (NaiveOrthogonal.globalRing X)) := by
    apply PrimeSpectrum.ext; apply Ideal.ext; intro r; rfl
  exact h.symm.trans hp

/-- The localization is the stalk of the original Scheme at the specified actual point. -/
def stalkEquiv : RationalIdentity.PointRing (evaluation X a) ≃+*
    X.left.presheaf.stalk (a.left (UnitFibreScheme.fieldPoint (k := k))) := by
  let x := a.left (UnitFibreScheme.fieldPoint (k := k))
  let q : PrimeSpectrum (NaiveOrthogonal.globalRing X) :=
    ⟨RationalIdentity.pointIdeal (evaluation X a), inferInstance⟩
  exact (StructureSheaf.stalkIso (NaiveOrthogonal.globalRing X) q).toRingEquiv.trans
    (((Spec (CommRingCat.of (NaiveOrthogonal.globalRing X))).presheaf.stalkCongr
      (.of_eq (gammaPoint X a).symm)).commRingCatIsoToRingEquiv.trans
      (asIso (X.left.isoSpec.hom.stalkMap x)).commRingCatIsoToRingEquiv)

end LocalDensityMass.AffineRationalFibre
