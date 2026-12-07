import LocalDensityMass.Foundations.Representations.ClosedSubgroupRepresentation
import LocalDensityMass.Foundations.Representations.FiniteCoordinateRepresentation
import LocalDensityMass.Foundations.Representations.ClosedGaStabilizer

/-! The finite coordinate representation of an arbitrary affine
group and the exact all-scheme subspace stabilizer of its given closed Ga.
The finite carrier, basis and full coaction are constructed internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosedGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [CharP κ 2]
local instance genericRepresentationGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]

local instance gaRepGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance gaRepGAffine : IsAffine (G).left := inferInstance
local instance gaRepRGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) := AffineFieldFlat.coordinateGroup _
local instance gaRepNGroup : GrpObj (AdditiveGroupScheme.object κ) :=
  AdditiveGroupScheme.groupObject κ
local instance gaRepNAffine : IsAffine (AdditiveGroupScheme.object κ).left := inferInstanceAs (IsAffine (Spec _))
local instance gaRepSGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (AdditiveGroupScheme.object κ))) := AffineFieldFlat.coordinateGroup _
local instance gaRepCoordinateHom : IsMonHom
    (AffineEtaleReduction.affineMap (definingCoordinates (jGa := jGa))) := by
  letI := (inferInstance : IsMonHom jGa)
  exact AffineFieldFlat.coordinate_isMonHom _
local instance gaRepCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jGa := jGa)) :=
  gaSepCarrierFinite (jGa := jGa)

/-- A basis of given finite ambient carrier; rank zero is allowed. -/
def finiteCoordinateBasis :
    Basis (Fin (Module.finrank κ (finiteCoordinateCarrier (jGa := jGa)))) κ
      (finiteCoordinateCarrier (jGa := jGa)) := by
  letI := gaSepRFinite (G := G)
  exact AffineFiniteCoalgebraCore.basis (k := κ) (NaiveOrthogonal.globalRing (G))
    (definingGenerators (jGa := jGa))

/-- Given affine group group representation, from
its full coaction and Gamma-Spec isomorphism. -/
def finiteSchemeRepresentation : SchemeLinear.Representation
    (G) (finiteCoordinateBasis (jGa := jGa)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteCoordinateModel.representation (k := κ) (G)
    (definingGenerators (jGa := jGa))

/-- The represented action is literally the old entire scalar translation
operator, for every receiving algebra. -/
theorem finiteSchemeRepresentation_operators
    (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ G) :
    SchemeLinear.operators _ (finiteCoordinateBasis (jGa := jGa))
      (finiteSchemeRepresentation (jGa := jGa)) T p =
    finiteTranslationOperator (jGa := jGa) T
      (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (G))
        (p ≫ (ComponentAffine.globalIso (G)).hom)) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteSchemeRepresentation_operators (jSub := jGa) T p

/-- Entire scalar naturality of the same old translation operators, now from
the scheme representation, with no receiving-ring geometry premise. -/
theorem finiteSchemeRepresentation_natural
    {T U : Type u} [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
    (f : T →ₐ[κ] U) (p : AffineEtaleReduction.affine (A := κ) T ⟶ G)
    (z : T ⊗[κ] finiteCoordinateCarrier (jGa := jGa)) :
    ScalarExtension.map f (SchemeLinear.operators _ (finiteCoordinateBasis (jGa := jGa))
      (finiteSchemeRepresentation (jGa := jGa)) T p z) =
    SchemeLinear.operators _ (finiteCoordinateBasis (jGa := jGa))
      (finiteSchemeRepresentation (jGa := jGa)) U (AffineEtaleReduction.affineMap f ≫ p)
      (ScalarExtension.map f z) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteSchemeRepresentation_natural (jSub := jGa) f p z

/-- Every given Ga point and its inverse preserve the whole scalar-extended
ideal subspace under the represented the given affine group action. -/
theorem finiteSchemeRepresentation_subgroup_stable
    (T : Type u) [CommRing T] [Algebra κ T]
    (q : AffineEtaleReduction.affine (A := κ) T ⟶ AdditiveGroupScheme.object κ)
    (z : T ⊗[κ] finiteIdealSpace (jGa := jGa)) :
    SchemeLinear.operators _ (finiteCoordinateBasis (jGa := jGa))
      (finiteSchemeRepresentation (jGa := jGa)) T (q ≫ jGa)
      (finiteScalarInclusion (jGa := jGa) T z) ∈
        LinearMap.range (finiteScalarInclusion (jGa := jGa) T) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteSchemeRepresentation_subgroup_stable (jSub := jGa) T q z

/-- The group representation on every scheme test, with the
whole Gamma(X)-extended finite carrier and its matrix action. -/
def finiteSchemePointOperator (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ G) :
    Module.End (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.globalRing X ⊗[κ] finiteCoordinateCarrier (jGa := jGa)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteCoordinateModel.schemeOperator (k := κ) (G)
    (definingGenerators (jGa := jGa)) X p

/-- The entire scheme action is the same old translation operator. -/
theorem finiteSchemePointOperator_eq (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ G) :
    finiteSchemePointOperator (jGa := jGa) X p =
    finiteTranslationOperator (jGa := jGa) (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (G)) X
        (p ≫ (ComponentAffine.globalIso (G)).hom)) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteSchemePointOperator_eq (jSub := jGa) X p

/-- The represented group action has EXACTLY the same whole-subspace
stabilizer on every scheme test: unique given Ga lifts. -/
theorem finiteSchemeRepresentation_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∀ z : NaiveOrthogonal.globalRing X ⊗[κ] finiteIdealSpace (jGa := jGa),
      finiteSchemePointOperator (jGa := jGa) X p
        (finiteScalarInclusion (jGa := jGa) (NaiveOrthogonal.globalRing X) z) ∈
      LinearMap.range (finiteScalarInclusion (jGa := jGa) (NaiveOrthogonal.globalRing X))) ↔
    ∃! q : X ⟶ AdditiveGroupScheme.object κ,
      q ≫ jGa = p := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteSchemeRepresentation_stabilizer_allScheme (jSub := jGa) X p

end LocalDensityMass.ClosedGa
