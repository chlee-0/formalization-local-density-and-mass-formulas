import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension

/-! An open subgroup has the whole group's dimension.
The group units and the open-immersion stalk map identify
unit stalks. Finite type of the subgroup is derived from its inclusion.
No connectedness, reducedness, smoothness or component-purity input is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupGammaUnitFibre
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {H G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [GrpObj G]
  (j : H ⟶ G) [IsMonHom j] [IsOpenImmersion j.left]

/-- The inclusion sends the subgroup unit to the unit. -/
theorem openUnit_image :
    j.left ((unitPoint H).left (UnitFibreScheme.fieldPoint (k := k))) =
      (unitPoint G).left (UnitFibreScheme.fieldPoint (k := k)) := by
  exact congrArg (fun f : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G =>
    f.left (UnitFibreScheme.fieldPoint (k := k))) (IsMonHom.one_hom j)

/-- Both maps of the open immersion at the same rational units.
This is a ring equivalence. No implicit scalar structure is asserted. -/
def openUnitStalkEquiv :
    G.left.presheaf.stalk ((unitPoint G).left (UnitFibreScheme.fieldPoint (k := k))) ≃+*
      H.left.presheaf.stalk ((unitPoint H).left (UnitFibreScheme.fieldPoint (k := k))) :=
  (G.left.presheaf.stalkCongr (.of_eq (openUnit_image j).symm)).commRingCatIsoToRingEquiv.trans
    (asIso (j.left.stalkMap
      ((unitPoint H).left (UnitFibreScheme.fieldPoint (k := k))))).commRingCatIsoToRingEquiv

/-- The forward map is the inclusion's stalk map after the unit equality. -/
theorem openUnitStalkEquiv_apply
    (x : G.left.presheaf.stalk ((unitPoint G).left (UnitFibreScheme.fieldPoint (k := k)))) :
    openUnitStalkEquiv j x = j.left.stalkMap
      ((unitPoint H).left (UnitFibreScheme.fieldPoint (k := k)))
      ((G.left.presheaf.stalkCongr (.of_eq (openUnit_image j).symm)).hom x) := rfl

include j
/-- Finite type follows from the open immersion and structure map. -/
theorem openSubgroup_finiteType [LocallyOfFiniteType G.hom] : LocallyOfFiniteType H.hom := by
  rw [← j.w]
  infer_instance

/-- The open subgroup and whole finite-type affine group have equal
scheme dimension. Affineness is geometric input. No dimension certificate is received. -/
theorem openSubgroup_dimension [IsAffine H.left] [IsAffine G.left]
    [LocallyOfFiniteType G.hom] : topologicalKrullDim H.left = topologicalKrullDim G.left := by
  letI := openSubgroup_finiteType j
  rw [scheme_dimension_eq_unit H, scheme_dimension_eq_unit G]
  exact (ringKrullDim_eq_of_ringEquiv (openUnitStalkEquiv j)).symm

/-- The same Gamma coordinate dimensions agree as well. -/
theorem openSubgroup_global_krullDim [IsAffine H.left] [IsAffine G.left]
    [LocallyOfFiniteType G.hom] :
    ringKrullDim (NaiveOrthogonal.globalRing H) = ringKrullDim (NaiveOrthogonal.globalRing G) :=
by
  have hH : topologicalKrullDim H.left = ringKrullDim (NaiveOrthogonal.globalRing H) :=
    (H.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq H.left.isoSpec.hom).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have hG : topologicalKrullDim G.left = ringKrullDim (NaiveOrthogonal.globalRing G) :=
    (G.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq G.left.isoSpec.hom).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  exact hH.symm.trans ((openSubgroup_dimension j).trans hG)
end LocalDensityMass.GroupGammaUnitFibre
