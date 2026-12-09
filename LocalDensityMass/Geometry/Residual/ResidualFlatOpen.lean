import LocalDensityMass.Foundations.FlatDescent.FieldPullbackPointLifts
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosedFieldPointsBasic
import LocalDensityMass.Foundations.FlatDescent.GroupFlatFromOpen

/-! OLD geometric lifts give same source-TARGET fibre translation
parameters. A nonempty flat target open is exactly the remaining
faithful-flatness obligation; its existence is not asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] [Algebra.IsAlgebraic κ K]

/-- Source-TARGET field-unit point surjectivity from OLD full preimages. -/
theorem residualProductPullback_unit_surjective :
    Function.Surjective (fun p : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.componentResidueObject D m) =>
      p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.residualProductMap D m hm)) := by
  apply FieldPullbackPoints.unit_surjective K (L.residualProductMap D m hm)
  intro q
  obtain ⟨p,hp,_⟩ := L.geometricResidualProduct_preimage D (K := K) m hm q
  exact ⟨p,hp⟩

/-- Whole flatness is equivalent to a nonempty flat target open
in THIS geometric fibre. No flat-open existence certificate is supplied. -/
theorem residualProduct_flat_iff_geometric_open :
    Flat (L.residualProductMap D m hm).left ↔
      ∃ V : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
          (L.residualProductTarget D)).left.Opens,
        (V : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
          (L.residualProductTarget D)).left).Nonempty ∧
        Flat (pullback.fst V.ι ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
          (L.residualProductMap D m hm)).left) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let G := L.componentResidueObject D m
  let H := L.residualProductTarget D
  letI : GrpObj G := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj H := L.residualProductGroup D
  letI : GrpObj (T.obj G) := Functor.grpObjObj (F := T)
  letI : GrpObj (T.obj (Over.mk (L.componentResidueProjection D m))) := Functor.grpObjObj (F := T)
  letI : GrpObj (T.obj H) := Functor.grpObjObj (F := T)
  letI := L.residualProductMap_isMonHom D m hm
  letI : IsMonHom (T.map (L.residualProductMap D m hm)) := Functor.map.instIsMonHom (F := T) _ _ _
  letI := (L.residualProduct_geometry D).2
  letI : IsAffine H.left := (L.residualProduct_geometry D).1
  letI : LocallyOfFiniteType (T.obj H).hom :=
    (AffineGeometricFinite.field_geometry H
      (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).2
  exact (L.residualProductPullback_flat_iff D m hm K).symm.trans
    (GroupFlatOpen.flat_iff_nonempty_open (T.map (L.residualProductMap D m hm))
      (L.residualProductPullback_unit_surjective D m hm K))

/-- Canonical closure suffices for the remaining faithful-flatness existence
obligation on same phi, including mixed/zero/empty support. -/
theorem residualProduct_faithfullyFlat_iff_closure_open :
    (L.residualProductMap D m hm).left.appTop.hom.FaithfullyFlat ↔
      ∃ V : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
          (L.residualProductTarget D)).left.Opens,
        (V : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
          (L.residualProductTarget D)).left).Nonempty ∧
        Flat (pullback.fst V.ι ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
          (L.residualProductMap D m hm)).left) := by
  exact (L.residualProduct_faithfullyFlat_iff_flat D m hm).trans
    (L.residualProduct_flat_iff_geometric_open D m hm (AlgebraicClosure κ))

end LocalDensityMass.BasedLattice
