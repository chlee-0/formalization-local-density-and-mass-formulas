import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! True source-TARGET isomorphism squares preserve the whole flat target open.
Both pullback projections are retained, without a flatness certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace LocalDensityMass.TranslatedFlatOpen
variable {G H U : Scheme.{u}} (f : G ⟶ H) (α : G ≅ G) (β : H ≅ H)
  (h : α.hom ≫ f = f ≫ β.hom) (j : U ⟶ H)

include h in
theorem inverse_square : α.inv ≫ f = f ≫ β.inv := by
  apply (cancel_epi α.hom).mp
  rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp,← Category.assoc,h,
    Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- Entire translated target pullback is the old pullback with source inverse. -/
def comparison : pullback (j ≫ β.hom) f ≅ pullback j f :=
  asIso (pullback.map (j ≫ β.hom) f j f (𝟙 U) α.inv β.inv
    (by simp) (inverse_square f α β h).symm)

theorem comparison_fst : (comparison f α β h j).hom ≫ pullback.fst j f =
    pullback.fst (j ≫ β.hom) f := by
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem comparison_snd : (comparison f α β h j).hom ≫ pullback.snd j f =
    pullback.snd (j ≫ β.hom) f ≫ α.inv := pullback.lift_snd _ _ _

include h in
/-- True flatness on the old open's entire preimage survives target translation. -/
theorem flat [Flat (pullback.fst j f)] : Flat (pullback.fst (j ≫ β.hom) f) := by
  rw [← comparison_fst f α β h j]
  infer_instance

end LocalDensityMass.TranslatedFlatOpen
