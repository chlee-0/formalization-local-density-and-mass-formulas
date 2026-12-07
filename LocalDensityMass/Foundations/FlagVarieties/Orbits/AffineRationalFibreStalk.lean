import LocalDensityMass.Foundations.FlagVarieties.Orbits.RationalEvaluationStalk
import LocalDensityMass.Foundations.FlagVarieties.Orbits.RationalFibreQuotientStalk
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitDimension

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

variable {X} {Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Y.left]
  (f : X ⟶ Y)

variable {P : Scheme.{u}} (i : P ⟶ X.left) (p : P ⟶ NaiveOrthogonal.Base (A := k))
  (hp : IsPullback i p f.left (a ≫ f).left)
  (v : NaiveOrthogonal.Base (A := k) ⟶ P)
  (hi : v ≫ i = a.left) (hb : v ≫ p = 𝟙 _)

include hp hi hb in
/-- The flat local dimension formula holds for actual affine points and the whole fibre.
The target requires no group structure. -/
theorem dimension_add [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [Flat f.left] :
    ringKrullDim (X.left.presheaf.stalk (a.left (UnitFibreScheme.fieldPoint (k := k)))) =
      ringKrullDim (Y.left.presheaf.stalk
        ((a ≫ f).left (UnitFibreScheme.fieldPoint (k := k)))) +
      ringKrullDim (P.presheaf.stalk (v (UnitFibreScheme.fieldPoint (k := k)))) := by
  letI := ComponentAffine.globalFiniteType X
  letI := ComponentAffine.globalFiniteType Y
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing X) := Algebra.FiniteType.isNoetherianRing k _
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing Y) := Algebra.FiniteType.isNoetherianRing k _
  let φ := RationalIdentity.comparison (evaluation Y (a ≫ f)) (evaluation X a)
    (NaiveOrthogonal.globalPullback f) (evaluation_natural a f)
  let hcomap := RationalIdentity.pointIdeal_comap (evaluation Y (a ≫ f)) (evaluation X a)
    (NaiveOrthogonal.globalPullback f) (evaluation_natural a f)
  letI : IsLocalHom φ.toRingHom := Localization.isLocalHom_localRingHom
    (RationalIdentity.pointIdeal (evaluation Y (a ≫ f)))
    (RationalIdentity.pointIdeal (evaluation X a)) (NaiveOrthogonal.globalPullback f).toRingHom hcomap
  have hfglobal : (NaiveOrthogonal.globalPullback f).toRingHom.Flat := f.left.flat_appTop
  have hflat : φ.toRingHom.Flat := hfglobal.localRingHom
    (RationalIdentity.pointIdeal (evaluation X a))
    (RationalIdentity.pointIdeal (evaluation Y (a ≫ f))) hcomap
  have h := FlatLocalDimension.dimension_add φ.toRingHom hflat
  rw [ringKrullDim_eq_of_ringEquiv (stalkEquiv X a),
    ringKrullDim_eq_of_ringEquiv (stalkEquiv Y (a ≫ f)),
    ringKrullDim_eq_of_ringEquiv (quotientStalkEquiv a f i p hp v hi hb)] at h
  exact h

end LocalDensityMass.AffineRationalFibre
