import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitScalarDimension
import LocalDensityMass.Foundations.FlagVarieties.Orbits.PointedOrbitFibre
import LocalDensityMass.Foundations.FlagVarieties.Orbits.RationalFibreStalk

/-! Actual rational-basepoint fibre and whole local dimension for the original orbit projection. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group

/-- The original whole stabilizer is the fibre at the ACTUAL original H unit. -/
def quotientFieldFlagOrbitUnitFibreIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left ≅
      pullback (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
        (η[L.quotientFieldAmbientConnectedObject D m hm K] ≫
          L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  exact PointedOrbitFibre.iso _ _
    (fun X a => L.quotientFieldFlagOrbitProjection_stabilizer_iff D m hm K s bs q a)

/-- All FOUR projection triangles use the SAME original stabilizer inclusion. -/
theorem quotientFieldFlagOrbitUnitFibreIso_projections
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    let e := L.quotientFieldFlagOrbitUnitFibreIso D m hm K s bs q
    let j := (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q).left
    let p := (toUnit (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left
    e.hom ≫ pullback.fst _ _ = j ∧ e.hom ≫ pullback.snd _ _ = p ∧
    e.inv ≫ j = pullback.fst _ _ ∧ e.inv ≫ p = pullback.snd _ _ := by
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  exact PointedOrbitFibre.projections _ _
    (fun X a => L.quotientFieldFlagOrbitProjection_stabilizer_iff D m hm K s bs q a)

/-- The SAME whole stabilizer group unit is the actual fibre unit, as a whole morphism. -/
theorem quotientFieldFlagOrbitUnitFibreIso_unit
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
    η[L.quotientFieldFlagStabilizerFibre D m hm K s bs q].left ≫
      (L.quotientFieldFlagOrbitUnitFibreIso D m hm K s bs q).hom =
    pullback.lift η[L.quotientFieldAmbientConnectedObject D m hm K].left
      (𝟙 (NaiveOrthogonal.Base (A := K))) (by
        change _ = 𝟙 _ ≫ _; rw [Category.id_comp]; rfl) := by
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
  letI := L.quotientFieldFlagStabilizer_group D m hm K s bs q
  exact PointedOrbitFibre.unit _ _
    (fun X a => L.quotientFieldFlagOrbitProjection_stabilizer_iff D m hm K s bs q a)

/-- The original flat projection satisfies local dimension addition at its actual unit.
The image Scheme is not assumed affine or a group. -/
theorem quotientFieldFlagOrbitUnitStalk_dimension_add
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
    let H := L.quotientFieldAmbientConnectedObject D m hm K
    let O := L.quotientFieldFlagOrbitScheme D m hm K s bs q
    let π := L.quotientFieldFlagOrbitProjection D m hm K s bs q
    let S := L.quotientFieldFlagStabilizerFibre D m hm K s bs q
    ringKrullDim (H.left.presheaf.stalk (η[H].left (UnitFibreScheme.fieldPoint (k := K)))) =
      ringKrullDim (O.left.presheaf.stalk ((η[H] ≫ π).left
        (UnitFibreScheme.fieldPoint (k := K)))) +
      ringKrullDim (S.left.presheaf.stalk (η[S].left (UnitFibreScheme.fieldPoint (k := K)))) := by
  letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  letI := L.quotientFieldFlagStabilizer_group D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_affine D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_flat D m hm K s bs q
  letI := (L.quotientFieldFlagOrbitScheme_geometry D m hm K s bs q).1
  let j := L.quotientFieldFlagStabilizerInclusion D m hm K s bs q
  let π := L.quotientFieldFlagOrbitProjection D m hm K s bs q
  have hp := (PointedOrbitFibre.square j π
    (fun X a => L.quotientFieldFlagOrbitProjection_stabilizer_iff D m hm K s bs q a)).map
      (Over.forget (NaiveOrthogonal.Base (A := K)))
  let H := L.quotientFieldAmbientConnectedObject D m hm K
  let S := L.quotientFieldFlagStabilizerFibre D m hm K s bs q
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  exact RationalAffineNeighborhood.dimension_add π η[H] j.left (toUnit S).left hp η[S].left
    (congrArg (fun z => z.left) (IsMonHom.one_hom j))
    (congrArg (fun z : SpecPoint ⟶ SpecPoint => z.left)
      (Subsingleton.elim (η[S] ≫ toUnit S) (𝟙 _)))

/-- The whole H and S dimensions reduce the orbit formula to ONE actual target stalk. -/
theorem quotientFieldFlagOrbit_dimension_eq_basepoint_add_stabilizer
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    let H := L.quotientFieldAmbientConnectedObject D m hm K
    let O := L.quotientFieldFlagOrbitScheme D m hm K s bs q
    let π := L.quotientFieldFlagOrbitProjection D m hm K s bs q
    let S := L.quotientFieldFlagStabilizerFibre D m hm K s bs q
    topologicalKrullDim H.left =
      ringKrullDim (O.left.presheaf.stalk ((η[H] ≫ π).left
        (UnitFibreScheme.fieldPoint (k := K)))) + topologicalKrullDim S.left := by
  letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  let H := L.quotientFieldAmbientConnectedObject D m hm K
  let O := L.quotientFieldFlagOrbitScheme D m hm K s bs q
  let π := L.quotientFieldFlagOrbitProjection D m hm K s bs q
  let S := L.quotientFieldFlagStabilizerFibre D m hm K s bs q
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  have h := L.quotientFieldFlagOrbitUnitStalk_dimension_add D m hm K s bs q
  have hH : topologicalKrullDim H.left = ringKrullDim
      (H.left.presheaf.stalk (η[H].left (UnitFibreScheme.fieldPoint (k := K)))) :=
    GroupGammaUnitFibre.scheme_dimension_eq_unit H
  have hS : topologicalKrullDim S.left = ringKrullDim
      (S.left.presheaf.stalk (η[S].left (UnitFibreScheme.fieldPoint (k := K)))) :=
    GroupGammaUnitFibre.scheme_dimension_eq_unit S
  exact hH.trans (h.trans (congrArg (fun d => ringKrullDim
    (O.left.presheaf.stalk ((η[H] ≫ π).left (UnitFibreScheme.fieldPoint (k := K)))) + d) hS.symm))

/-- Actual finite dimensions satisfy h=o+t before subtraction; o is the basepoint stalk dimension. -/
theorem quotientFieldFlagOrbitUnitStalk_nat_dimensions
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    let H := L.quotientFieldAmbientConnectedObject D m hm K
    let O := L.quotientFieldFlagOrbitScheme D m hm K s bs q
    let π := L.quotientFieldFlagOrbitProjection D m hm K s bs q
    let S := L.quotientFieldFlagStabilizerFibre D m hm K s bs q
    ∃ h o t : ℕ, topologicalKrullDim H.left = (h : WithBot ENat) ∧
      ringKrullDim (O.left.presheaf.stalk ((η[H] ≫ π).left
        (UnitFibreScheme.fieldPoint (k := K)))) = (o : WithBot ENat) ∧
      topologicalKrullDim S.left = (t : WithBot ENat) ∧ h = o+t := by
  letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  letI := (L.quotientFieldFlagOrbitScheme_geometry D m hm K s bs q).2.1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  obtain ⟨h,hh⟩ := AffineGroupScalarDimension.nat_dimension
    (L.quotientFieldAmbientConnectedObject D m hm K)
  obtain ⟨t,ht⟩ := L.quotientFieldFlagStabilizer_nat_dimension D m hm K s bs q
  obtain ⟨o,ho⟩ := FlatLocalDimension.exists_nat_dimension
    ((L.quotientFieldFlagOrbitScheme D m hm K s bs q).left.presheaf.stalk
      ((η[L.quotientFieldAmbientConnectedObject D m hm K] ≫
        L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
        (UnitFibreScheme.fieldPoint (k := K))))
  refine ⟨h,o,t,hh,ho,ht,?_⟩
  have hadd := L.quotientFieldFlagOrbit_dimension_eq_basepoint_add_stabilizer
    D m hm K s bs q
  dsimp only at hadd
  rw [hh,ho,ht] at hadd
  exact_mod_cast hadd


end LocalDensityMass.BasedLattice
