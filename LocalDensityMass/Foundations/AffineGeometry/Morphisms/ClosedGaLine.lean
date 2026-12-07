import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedSubgroupLine
import LocalDensityMass.Foundations.CotangentTheory.AdaptedSubspaceLine
import LocalDensityMass.Foundations.FlatDescent.ClosedGaTensor

/-! The constructed adapted alternating line detects the given closed Ga
on every scheme test. No receiving reducedness, line-stabilizer certificate
or invariant-vector hypothesis is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosedGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [CharP κ 2]
local instance genericLineGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]

local instance reusedLineGaAffine : IsAffine (AdditiveGroupScheme.object κ).left :=
  inferInstanceAs (IsAffine (Spec _))

local instance lineCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jGa := jGa)) :=
  gaRepCarrierFinite (jGa := jGa)

/-- Complement and basis adapted to given ideal space W. -/
def idealAdaptedCoordinates : AdaptedSubspace.Data (finiteIdealSpace (jGa := jGa))
    (Module.finrank κ (finiteCoordinateCarrier (jGa := jGa))) :=
  AdaptedSubspace.data (finiteCoordinateBasis (jGa := jGa)) (finiteIdealSpace (jGa := jGa))

/-- ONE residue field vector in the existing degree-dim(W) carrier. -/
def originalAlternatingVector :
    tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa)) → κ :=
  AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jGa := jGa)) κ
    (finiteCoordinateBasis (jGa := jGa))

/-- All coordinates of the scalar-extended same vector. -/
def alternatingLineCoordinates (T : Type u) [CommRing T] [Algebra κ T] :
    Fin (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa)))) → T :=
  AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jGa := jGa)) T
    (finiteCoordinateBasis (jGa := jGa)) ∘
      (FiniteTensorMatrix.number _ (idealTensorDegree (jGa := jGa))).symm

/-- Entire receiving scalar square of ONE residue field tensor vector. -/
theorem alternatingLineCoordinates_scalar (T : Type u) [CommRing T] [Algebra κ T]
    (i : Fin (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa))))) :
    algebraMap κ T (alternatingLineCoordinates (jGa := jGa) κ i) =
      alternatingLineCoordinates (jGa := jGa) T i := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.alternatingLineCoordinates_scalar (jSub := jGa) T i

/-- The vector is nonzero, including W=0 and V=0. -/
theorem originalAlternatingVector_ne_zero : originalAlternatingVector (jGa := jGa) ≠ 0 := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.originalAlternatingVector_ne_zero (jSub := jGa)

/-- The transported alternating vector has a retained linear coordinate one
in every receiving algebra, not just a nonzero geometric coordinate. -/
theorem alternatingLine_primitive (T : Type u) [CommRing T] [Algebra κ T] :
    (FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (idealAdaptedCoordinates (jGa := jGa)) T (finiteCoordinateBasis (jGa := jGa)))).mulVec
      (AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jGa := jGa)) T
        (finiteCoordinateBasis (jGa := jGa)))
      (idealAdaptedCoordinates (jGa := jGa)).tuple = 1 := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.alternatingLine_primitive (jSub := jGa) T

/-- The whole line stabilizer under the represented tensor action on
every scheme test is exactly the unique chosen Ga lift condition. -/
theorem alternatingLine_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∃ c : NaiveOrthogonal.globalRing X,
      (tensorPointArrays (jGa := jGa) (idealTensorDegree (jGa := jGa)) X p).matrix.mulVec
          (alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X)) =
        c • alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X)) ↔
    ∃! q : X ⟶ AdditiveGroupScheme.object κ,
      q ≫ jGa = p := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.alternatingLine_stabilizer_allScheme (jSub := jGa) X p

/-- The chosen Ga preserves this same alternating line on every scheme
 test. No character-triviality or fixed-vector conclusion is asserted. -/
theorem alternatingLine_subgroup_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (q : X ⟶ AdditiveGroupScheme.object κ) :
    ∃ c : NaiveOrthogonal.globalRing X,
      (tensorPointArrays (jGa := jGa) (idealTensorDegree (jGa := jGa)) X
        (q ≫ jGa)).matrix.mulVec
          (alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X)) =
        c • alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.alternatingLine_subgroup_allScheme (jSub := jGa) X q

end LocalDensityMass.ClosedGa
