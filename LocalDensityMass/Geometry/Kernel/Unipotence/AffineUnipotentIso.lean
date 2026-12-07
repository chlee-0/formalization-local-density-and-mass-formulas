import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction

/-! Scheme group isomorphisms transport whole rational unipotence. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.SchemeLinear
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left]
  (e : G ≅ H) [IsMonHom e.hom]

include e in
theorem unipotent_of_group_iso (hG : IsUnipotent G) : IsUnipotent H := by
  intro W _ _ _ _ N c s
  letI : GrpObj (Unitriangular.glObject k N) := NaiveOrthogonal.groupObject 0
  let r : Representation G c := ⟨e.hom ≫ s.morphism,CategoryTheory.instIsMonHomComp _ _⟩
  obtain ⟨v,hv,he⟩ := hG W N c r
  refine ⟨v,hv,(invariant_iff_all_actions H c s v).mpr ?_⟩
  intro T _ _ p a
  have h := (invariant_iff_all_actions G c r v).mp he T (p ≫ e.inv) a
  have ho : operators G c r T (p ≫ e.inv) = operators H c s T p := by
    change (LinearMap.toMatrixAlgEquiv (c.baseChange T)).symm
        ((NaiveOrthogonal.affinePointsMulEquiv 0 T ((p ≫ e.inv) ≫ (e.hom ≫ s.morphism))).matrix) =
      (LinearMap.toMatrixAlgEquiv (c.baseChange T)).symm
        ((NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ s.morphism)).matrix)
    exact congrArg (fun z : AffineEtaleReduction.affine (A := k) T ⟶ Unitriangular.glObject k N =>
      (LinearMap.toMatrixAlgEquiv (c.baseChange T)).symm
        ((NaiveOrthogonal.affinePointsMulEquiv 0 T z).matrix))
          ((Category.assoc p e.inv (e.hom ≫ s.morphism)).trans
            (congrArg (fun z : H ⟶ Unitriangular.glObject k N => p ≫ z)
              (e.inv_hom_id_assoc s.morphism)))
  rw [ho] at h
  exact h

end LocalDensityMass.SchemeLinear
