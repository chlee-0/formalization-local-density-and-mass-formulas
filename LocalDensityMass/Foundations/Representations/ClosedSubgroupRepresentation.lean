import LocalDensityMass.Foundations.Representations.FiniteCoordinateRepresentation
import LocalDensityMass.Foundations.Representations.ClosedSubgroupStabilizer

/-! The finite coordinate representation of an arbitrary affine
group and the exact all-scheme subspace stabilizer of its given closed subgroup.
The finite carrier, basis and full coaction are constructed internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosedSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ]
variable {G H : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [GrpObj H] [IsAffine H.left]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jSub : H ⟶ G) [IsMonHom jSub] [IsClosedImmersion jSub.left]

local instance subgroupRepGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance subgroupRepGAffine : IsAffine (G).left := inferInstance
local instance subgroupRepRGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) := AffineFieldFlat.coordinateGroup _
local instance subgroupRepNGroup : GrpObj (H) :=
  (inferInstance : GrpObj H)
local instance subgroupRepNAffine : IsAffine (H).left := (inferInstance : IsAffine H.left)
local instance subgroupRepSGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (H))) := AffineFieldFlat.coordinateGroup _
local instance subgroupRepCoordinateHom : IsMonHom
    (AffineEtaleReduction.affineMap (definingCoordinates (jSub := jSub))) := by
  letI := (inferInstance : IsMonHom jSub)
  exact AffineFieldFlat.coordinate_isMonHom _
local instance subgroupRepCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jSub := jSub)) :=
  subgroupSepCarrierFinite (jSub := jSub)

/-- A basis of given finite ambient carrier; rank zero is allowed. -/
def finiteCoordinateBasis :
    Basis (Fin (Module.finrank κ (finiteCoordinateCarrier (jSub := jSub)))) κ
      (finiteCoordinateCarrier (jSub := jSub)) := by
  letI := subgroupSepRFinite (G := G)
  exact AffineFiniteCoalgebraCore.basis (k := κ) (NaiveOrthogonal.globalRing (G))
    (definingGenerators (jSub := jSub))

/-- Given affine group group representation, from
its full coaction and Gamma-Spec isomorphism. -/
def finiteSchemeRepresentation : SchemeLinear.Representation
    (G) (finiteCoordinateBasis (jSub := jSub)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteCoordinateModel.representation (k := κ) (G)
    (definingGenerators (jSub := jSub))

/-- The represented action is literally the old entire scalar translation
operator, for every receiving algebra. -/
theorem finiteSchemeRepresentation_operators
    (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ G) :
    SchemeLinear.operators _ (finiteCoordinateBasis (jSub := jSub))
      (finiteSchemeRepresentation (jSub := jSub)) T p =
    finiteTranslationOperator (jSub := jSub) T
      (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (G))
        (p ≫ (ComponentAffine.globalIso (G)).hom)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteCoordinateModel.operators_eq (k := κ) (G)
    (definingGenerators (jSub := jSub)) T p

/-- Entire scalar naturality of the same old translation operators, now from
the scheme representation, with no receiving-ring geometry premise. -/
theorem finiteSchemeRepresentation_natural
    {T U : Type u} [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
    (f : T →ₐ[κ] U) (p : AffineEtaleReduction.affine (A := κ) T ⟶ G)
    (z : T ⊗[κ] finiteCoordinateCarrier (jSub := jSub)) :
    ScalarExtension.map f (SchemeLinear.operators _ (finiteCoordinateBasis (jSub := jSub))
      (finiteSchemeRepresentation (jSub := jSub)) T p z) =
    SchemeLinear.operators _ (finiteCoordinateBasis (jSub := jSub))
      (finiteSchemeRepresentation (jSub := jSub)) U (AffineEtaleReduction.affineMap f ≫ p)
      (ScalarExtension.map f z) :=
  SchemeLinear.operators_natural _ _ _ f p z

/-- Every given subgroup point and its inverse preserve the whole scalar-extended
ideal subspace under the represented the affine group action. -/
theorem finiteSchemeRepresentation_subgroup_stable
    (T : Type u) [CommRing T] [Algebra κ T]
    (q : AffineEtaleReduction.affine (A := κ) T ⟶ H)
    (z : T ⊗[κ] finiteIdealSpace (jSub := jSub)) :
    SchemeLinear.operators _ (finiteCoordinateBasis (jSub := jSub))
      (finiteSchemeRepresentation (jSub := jSub)) T (q ≫ jSub)
      (finiteScalarInclusion (jSub := jSub) T z) ∈
        LinearMap.range (finiteScalarInclusion (jSub := jSub) T) := by
  rw [finiteSchemeRepresentation_operators]
  letI := subgroupSepRFinite (G := G)
  apply (FiniteSubgroupStabilizer.scalar_stabilizer_iff
    (definingCoordinates (jSub := jSub)) T
    (definingCoordinates_surjective (jSub := jSub)) _).mpr _ z
  have hs := AffineFieldFlat.coordinate_square (jSub)
  have hf : AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (G))
      ((q ≫ jSub) ≫
        (ComponentAffine.globalIso (G)).hom) =
      (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (H))
        (q ≫ (ComponentAffine.globalIso (H)).hom)).comp
          (definingCoordinates (jSub := jSub)) := by
    rw [Category.assoc,← hs,← Category.assoc]
    exact AffineGlobalCoordinates.coordinates_postcomp _ _
  rw [hf]
  intro r hr
  change (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (H))
    (q ≫ (ComponentAffine.globalIso (H)).hom))
    ((definingCoordinates (jSub := jSub)) r) = 0
  rw [show (definingCoordinates (jSub := jSub)) r = 0 from hr,map_zero]
/-- The group representation on every scheme test, with the
whole Gamma(X)-extended finite carrier and its matrix action. -/
def finiteSchemePointOperator (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ G) :
    Module.End (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.globalRing X ⊗[κ] finiteCoordinateCarrier (jSub := jSub)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteCoordinateModel.schemeOperator (k := κ) (G)
    (definingGenerators (jSub := jSub)) X p

/-- The entire scheme action is the same old translation operator. -/
theorem finiteSchemePointOperator_eq (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ G) :
    finiteSchemePointOperator (jSub := jSub) X p =
    finiteTranslationOperator (jSub := jSub) (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (G)) X
        (p ≫ (ComponentAffine.globalIso (G)).hom)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteCoordinateModel.schemeOperator_eq (k := κ) (G)
    (definingGenerators (jSub := jSub)) X p

/-- The represented group action has EXACTLY the same whole-subspace
stabilizer on every scheme test: unique given subgroup lifts. -/
theorem finiteSchemeRepresentation_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∀ z : NaiveOrthogonal.globalRing X ⊗[κ] finiteIdealSpace (jSub := jSub),
      finiteSchemePointOperator (jSub := jSub) X p
        (finiteScalarInclusion (jSub := jSub) (NaiveOrthogonal.globalRing X) z) ∈
      LinearMap.range (finiteScalarInclusion (jSub := jSub) (NaiveOrthogonal.globalRing X))) ↔
    ∃! q : X ⟶ H,
      q ≫ jSub = p := by
  rw [finiteSchemePointOperator_eq]
  exact finiteScalarStabilizer_allScheme (jSub := jSub) X p
end LocalDensityMass.ClosedSubgroup
