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

variable {X} {Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Y.left]
  (f : X ⟶ Y)

/-- An arbitrary affine map retains the actual two rational evaluations. -/
theorem evaluation_natural : (evaluation X a).comp (NaiveOrthogonal.globalPullback f) =
    evaluation Y (a ≫ f) := by
  apply AlgHom.ext
  have h : Spec.map (CommRingCat.ofHom
      ((evaluation X a).comp (NaiveOrthogonal.globalPullback f)).toRingHom) =
      Spec.map (CommRingCat.ofHom (evaluation Y (a ≫ f)).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (NaiveOrthogonal.globalPullback f).toRingHom ≫
      CommRingCat.ofHom (evaluation X a).toRingHom) = _
    rw [Spec.map_comp, evaluation_spec, evaluation_spec, Category.assoc]
    have hc : X.left.isoSpec.hom ≫ Spec.map
        (CommRingCat.ofHom (NaiveOrthogonal.globalPullback f).toRingHom) =
        f.left ≫ Y.left.isoSpec.hom := Scheme.isoSpec_hom_naturality f.left
    rw [hc]
    rfl
  have he := Spec.map_injective h
  intro c
  exact congrArg (fun z : CommRingCat.of (NaiveOrthogonal.globalRing Y) ⟶
    CommRingCat.of k => z c) he

variable {P : Scheme.{u}} (i : P ⟶ X.left) (p : P ⟶ NaiveOrthogonal.Base (A := k))
  (hp : IsPullback i p f.left (a ≫ f).left)
  (v : NaiveOrthogonal.Base (A := k) ⟶ P)
  (hi : v ≫ i = a.left) (hb : v ≫ p = 𝟙 _)

include hp in
/-- The same whole fibre square in the two actual affine Gamma coordinate systems. -/
theorem gamma_square : IsPullback (i ≫ X.left.isoSpec.hom) p
    (Spec.map (CommRingCat.ofHom (NaiveOrthogonal.globalPullback f).toRingHom))
    (Spec.map (CommRingCat.ofHom (evaluation Y (a ≫ f)).toRingHom)) :=
  hp.of_iso (Iso.refl _) X.left.isoSpec (Iso.refl _) Y.left.isoSpec
    (by simp only [Iso.refl_hom, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (Scheme.isoSpec_hom_naturality f.left).symm
    (by simp only [Iso.refl_hom, Category.id_comp]; exact (evaluation_spec _ _).symm)

/-- Quotient by the extended TARGET maximal ideal equals the retained WHOLE fibre stalk. -/
def quotientStalkEquiv :
    (RationalIdentity.PointRing (evaluation X a) ⧸
      (IsLocalRing.maximalIdeal (RationalIdentity.PointRing (evaluation Y (a ≫ f)))).map
        (RationalIdentity.comparison (evaluation Y (a ≫ f)) (evaluation X a)
          (NaiveOrthogonal.globalPullback f) (evaluation_natural a f)).toRingHom) ≃+*
      P.presheaf.stalk (v (UnitFibreScheme.fieldPoint (k := k))) :=
  UnitFibreScheme.retainedUnitStalkEquiv (evaluation Y (a ≫ f))
    (NaiveOrthogonal.globalPullback f) (evaluation X a) (evaluation_natural a f)
    (i ≫ X.left.isoSpec.hom) p (gamma_square a f i p hp) v
    (by rw [← Category.assoc,hi]; exact (evaluation_spec X a).symm) hb

end LocalDensityMass.AffineRationalFibre
