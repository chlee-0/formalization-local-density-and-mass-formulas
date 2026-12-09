import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupFiberNeighborhood

/-! The pullback adjunction converts OLD field-test preimages into
unit-valued points of the same source-TARGET field fibres. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory
universe u
namespace LocalDensityMass.FieldPullbackPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (K : Type u) [Field K] [Algebra k K]

def baseUnitIso :
    (Over.map (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj
      (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))) ≅ AffineEtaleReduction.affine (A := k) K :=
  Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ _ = 𝟙 _ ≫ _; rfl)

theorem unit_surjective {G H : Over (NaiveOrthogonal.Base (A := k))} (f : G ⟶ H)
    (hp : Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) K ⟶ G => p ≫ f)) :
    Function.Surjective (fun p : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G =>
        p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f) := by
  intro q
  let adj := Over.mapPullbackAdj (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
  let eG := adj.homEquiv (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))) G
  let eH := adj.homEquiv (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))) H
  obtain ⟨p,hp⟩ := hp ((baseUnitIso K).inv ≫ eH.symm q)
  change p ≫ f = (baseUnitIso K).inv ≫ eH.symm q at hp
  refine ⟨eG ((baseUnitIso K).hom ≫ p),?_⟩
  change (adj.homEquiv _ G) ((baseUnitIso K).hom ≫ p) ≫ _ = q
  rw [← adj.homEquiv_naturality_right]
  change eH (((baseUnitIso K).hom ≫ p) ≫ f) = q
  rw [Category.assoc,hp,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  exact eH.apply_symm_apply q

end LocalDensityMass.FieldPullbackPoints
