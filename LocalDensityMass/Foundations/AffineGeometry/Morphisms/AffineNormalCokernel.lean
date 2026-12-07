import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor

/-! A cokernel in affine GROUPS from the right-invariant
algebra. No finite type,flatness,coset sheaf or algebraic-group claim. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineNormalCokernel
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)

include hN in
theorem kills : letI := RightInvariantAffine.group j hN
    j ≫ RightInvariantAffine.projection j = 1 := by
  letI := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) := RightInvariantAffine.projection_isMonHom j hN
  rw [RightInvariantAffine.subgroup_unit,MonObj.one_comp]

include hN in
/-- The factor AND its group diagrams are constructed,not supplied. -/
theorem universal (Z : Over (NaiveOrthogonal.Base (A := k))) [GrpObj Z] [IsAffine Z.left]
    (g : G ⟶ Z) [IsMonHom g] (hg : j ≫ g = 1) :
    letI := RightInvariantAffine.group j hN
    ∃! a : RightInvariantAffine.object j ⟶ Z, IsMonHom a ∧ RightInvariantAffine.projection j ≫ a = g := by
  letI := RightInvariantAffine.group j hN
  obtain ⟨a,ha,hu⟩ := RightInvariantAffine.existsUnique_group_map_factor j g hg
  exact ⟨a,⟨RightInvariantAffine.scheme_factor_isMonHom j hN g a ha,ha⟩,fun b hb => hu b hb.2⟩

theorem coordinates_injective : Function.Injective (RightInvariantAffine.invariants j).val :=
  Subtype.val_injective

/-- Coefficients are the same invariant inclusion. -/
theorem projection_coordinates :
    NaiveOrthogonal.affineOverHomEquiv (RightInvariantAffine.invariants j) G
      (RightInvariantAffine.projection j) = (RightInvariantAffine.invariants j).val :=
  RightInvariantAffine.projection_coordinates j

include hN in
/-- The constructed quotient retains the whole identity-inversion law. -/
theorem inverse_identity (hi : (𝟙 G)⁻¹ = 𝟙 G) :
    letI := RightInvariantAffine.group j hN
    (𝟙 (RightInvariantAffine.object j))⁻¹ = 𝟙 _ := by
  letI := RightInvariantAffine.group j hN
  letI : IsAffine (RightInvariantAffine.object j).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsMonHom (RightInvariantAffine.projection j) := RightInvariantAffine.projection_isMonHom j hN
  apply RightInvariantAffine.scheme_precomposition_injective j (RightInvariantAffine.object j)
  calc
    RightInvariantAffine.projection j ≫ (𝟙 (RightInvariantAffine.object j))⁻¹ =
        (RightInvariantAffine.projection j ≫ 𝟙 _)⁻¹ := GrpObj.comp_inv _ _
    _ = (RightInvariantAffine.projection j)⁻¹ := congrArg Inv.inv (Category.comp_id _)
    _ = (𝟙 G ≫ RightInvariantAffine.projection j)⁻¹ := congrArg Inv.inv (Category.id_comp _).symm
    _ = (𝟙 G)⁻¹ ≫ RightInvariantAffine.projection j := (GrpObj.inv_comp _ _).symm
    _ = RightInvariantAffine.projection j := by rw [hi,Category.id_comp]
    _ = RightInvariantAffine.projection j ≫ 𝟙 _ := (Category.comp_id _).symm

include hN in
/-- Commutativity holds on every scheme test, without point-surjectivity. -/
theorem point_comm (hi : (𝟙 G)⁻¹ = 𝟙 G) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ RightInvariantAffine.object j) :
    letI := RightInvariantAffine.group j hN
    p*q = q*p := by
  letI := RightInvariantAffine.group j hN
  have hI : ∀ r : X ⟶ RightInvariantAffine.object j, r⁻¹ = r := by
    intro r
    have h := congrArg (fun f => r ≫ f) (inverse_identity j hN hi)
    simpa only [GrpObj.comp_inv,Category.comp_id] using h
  simpa only [hI] using mul_inv_rev p q

end LocalDensityMass.AffineNormalCokernel
