import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedSubgroupLine
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence

/-! Chevalley4.27 on the same chosen Borel of the same true Q_K.
The representation,primitive vector and line are from
its whole defining ideal. No stabilizer,adapted basis or line certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance borelLineCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelLineCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelLineCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelLineFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelLineFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelLineFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]

/-- Finite tensor carrier for the chosen Borel inclusion. -/
abbrev quotientFieldBorelLineIndex :=
  ClosedSubgroup.tensorIndex
    (jSub := (L.quotientFieldBorel D m hm K).inclusion)
    (ClosedSubgroup.idealTensorDegree
      (jSub := (L.quotientFieldBorel D m hm K).inclusion))

/-- Basis of the finite tensor carrier. -/
def quotientFieldBorelLineBasis : Module.Basis
    (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) K
    (L.quotientFieldBorelLineIndex D m hm K → K) :=
  ClosedSubgroup.tensorCoordinateBasis
    (jSub := (L.quotientFieldBorel D m hm K).inclusion) _

/-- Group representation of same true Q_K, not a supplied linear action. -/
def quotientFieldBorelLineRepresentation : SchemeLinear.Representation
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (L.quotientFieldBorelLineBasis D m hm K) :=
  ClosedSubgroup.idealTensorSchemeRepresentation
    (jSub := (L.quotientFieldBorel D m hm K).inclusion)

/-- ONE base-field vector,whose scalar extensions define the line. -/
def quotientFieldBorelLineVector :
    L.quotientFieldBorelLineIndex D m hm K → K :=
  ClosedSubgroup.originalAlternatingVector
    (jSub := (L.quotientFieldBorel D m hm K).inclusion)

theorem quotientFieldBorelLineVector_ne_zero :
    L.quotientFieldBorelLineVector D m hm K ≠ 0 :=
  ClosedSubgroup.originalAlternatingVector_ne_zero
    (jSub := (L.quotientFieldBorel D m hm K).inclusion)

/-- One-dimensional subspace of that same represented carrier. -/
def quotientFieldBorelLine : Submodule K
    (L.quotientFieldBorelLineIndex D m hm K → K) :=
  Submodule.span K {L.quotientFieldBorelLineVector D m hm K}

theorem quotientFieldBorelLine_finrank :
    Module.finrank K (L.quotientFieldBorelLine D m hm K) = 1 :=
  finrank_span_singleton (L.quotientFieldBorelLineVector_ne_zero D m hm K)

/-- All displayed scalar coordinates extend the same vector in
its constructed representation basis. -/
theorem quotientFieldBorelLineCoordinates_scalar
    (T : Type u) [CommRing T] [Algebra K T]
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    algebraMap K T ((L.quotientFieldBorelLineBasis D m hm K).repr
      (L.quotientFieldBorelLineVector D m hm K) i) =
    ClosedSubgroup.alternatingLineCoordinates
      (jSub := (L.quotientFieldBorel D m hm K).inclusion) T i :=
  ClosedSubgroup.alternatingLineCoordinates_repr
    (jSub := (L.quotientFieldBorel D m hm K).inclusion) T i

/-- Exact Chevalley line stabilizer on every scheme test,under the constructed group representation. No affine/reduced test premise. -/
theorem quotientFieldBorelLine_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (∃ c : NaiveOrthogonal.globalRing X,
      (NaiveOrthogonal.schemePointsMulEquiv 0 X
        (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)).matrix.mulVec
        (ClosedSubgroup.alternatingLineCoordinates
          (jSub := (L.quotientFieldBorel D m hm K).inclusion)
          (NaiveOrthogonal.globalRing X)) =
      c • ClosedSubgroup.alternatingLineCoordinates
        (jSub := (L.quotientFieldBorel D m hm K).inclusion)
        (NaiveOrthogonal.globalRing X)) ↔
    ∃! q : X ⟶ (L.quotientFieldBorel D m hm K).object,
      q ≫ (L.quotientFieldBorel D m hm K).inclusion = p :=
  ClosedSubgroup.alternatingLine_stabilizer_allScheme
    (jSub := (L.quotientFieldBorel D m hm K).inclusion) X p
end LocalDensityMass.BasedLattice
