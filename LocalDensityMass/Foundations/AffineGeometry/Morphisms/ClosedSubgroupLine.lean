import LocalDensityMass.Foundations.CotangentTheory.AdaptedSubspaceLine
import LocalDensityMass.Foundations.FlatDescent.ClosedSubgroupTensor

/-! The constructed adapted alternating line detects the given closed subgroup
on every scheme test. No receiving reducedness, line-stabilizer certificate
or invariant-vector hypothesis is supplied. -/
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

local instance lineCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jSub := jSub)) :=
  subgroupRepCarrierFinite (jSub := jSub)

/-- Complement and basis adapted to given ideal space W. -/
def idealAdaptedCoordinates : AdaptedSubspace.Data (finiteIdealSpace (jSub := jSub))
    (Module.finrank κ (finiteCoordinateCarrier (jSub := jSub))) :=
  AdaptedSubspace.data (finiteCoordinateBasis (jSub := jSub)) (finiteIdealSpace (jSub := jSub))

/-- ONE residue field vector in the existing degree-dim(W) carrier. -/
def originalAlternatingVector :
    tensorIndex (jSub := jSub) (idealTensorDegree (jSub := jSub)) → κ :=
  AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub)) κ
    (finiteCoordinateBasis (jSub := jSub))

/-- All coordinates of the scalar-extended same vector. -/
def alternatingLineCoordinates (T : Type u) [CommRing T] [Algebra κ T] :
    Fin (Fintype.card (tensorIndex (jSub := jSub) (idealTensorDegree (jSub := jSub)))) → T :=
  AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub)) T
    (finiteCoordinateBasis (jSub := jSub)) ∘
      (FiniteTensorMatrix.number _ (idealTensorDegree (jSub := jSub))).symm

/-- Entire receiving scalar square of ONE residue field tensor vector. -/
theorem alternatingLineCoordinates_scalar (T : Type u) [CommRing T] [Algebra κ T]
    (i : Fin (Fintype.card (tensorIndex (jSub := jSub) (idealTensorDegree (jSub := jSub))))) :
    algebraMap κ T (alternatingLineCoordinates (jSub := jSub) κ i) =
      alternatingLineCoordinates (jSub := jSub) T i :=
  AdaptedSubspace.scalarVector_base (idealAdaptedCoordinates (jSub := jSub)) T
    (finiteCoordinateBasis (jSub := jSub)) _

/-- The displayed scalar coordinates are exactly the coordinates of the
same vector in the representation basis. -/
theorem alternatingLineCoordinates_repr (T : Type u) [CommRing T] [Algebra κ T]
    (i : Fin (Fintype.card (tensorIndex (jSub := jSub) (idealTensorDegree (jSub := jSub))))) :
    algebraMap κ T
      ((tensorCoordinateBasis (jSub := jSub) (idealTensorDegree (jSub := jSub))).repr
        (originalAlternatingVector (jSub := jSub)) i) =
      alternatingLineCoordinates (jSub := jSub) T i := by
  rw [← alternatingLineCoordinates_scalar (jSub := jSub) T i]
  congr 1

/-- The vector is nonzero, including W=0 and V=0. -/
theorem originalAlternatingVector_ne_zero : originalAlternatingVector (jSub := jSub) ≠ 0 :=
  AdaptedSubspace.scalarVector_ne_zero (idealAdaptedCoordinates (jSub := jSub))
    (finiteCoordinateBasis (jSub := jSub))

/-- The transported alternating vector has a retained linear coordinate one
in every receiving algebra, not just a nonzero geometric coordinate. -/
theorem alternatingLine_primitive (T : Type u) [CommRing T] [Algebra κ T] :
    (FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (idealAdaptedCoordinates (jSub := jSub)) T (finiteCoordinateBasis (jSub := jSub)))).mulVec
      (AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub)) T
        (finiteCoordinateBasis (jSub := jSub)))
      (idealAdaptedCoordinates (jSub := jSub)).tuple = 1 :=
  AdaptedSubspace.scalarVector_primitive (idealAdaptedCoordinates (jSub := jSub)) T
    (finiteCoordinateBasis (jSub := jSub))

/-- The whole line stabilizer under the represented tensor action on
every scheme test is exactly the unique chosen subgroup lift condition. -/
theorem alternatingLine_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∃ c : NaiveOrthogonal.globalRing X,
      (tensorPointArrays (jSub := jSub) (idealTensorDegree (jSub := jSub)) X p).matrix.mulVec
          (alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X)) =
        c • alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X)) ↔
    ∃! q : X ⟶ H,
      q ≫ jSub = p := by
  rw [tensorSchemeRepresentation_allScheme]
  change (∃ c : NaiveOrthogonal.globalRing X,
    (FiniteTensorMatrix.numbered _ (finitePointArrays (jSub := jSub) X p).matrix).mulVec
        (alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X)) =
      c • alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X)) ↔ _
  rw [alternatingLineCoordinates,FiniteTensorMatrix.numbered_line_iff,
    AdaptedSubspace.scalarVector_line_iff _ _ _ _ _ (finitePointArrays (jSub := jSub) X p).inverse_mul]
  rw [← finiteSchemeRepresentation_stabilizer_allScheme (jSub := jSub) X p]
  change (∀ z ∈ LinearMap.range (finiteScalarInclusion (jSub := jSub) (NaiveOrthogonal.globalRing X)),
    finiteSchemePointOperator (jSub := jSub) X p z ∈
      LinearMap.range (finiteScalarInclusion (jSub := jSub) (NaiveOrthogonal.globalRing X))) ↔ _
  constructor
  · intro h z
    exact h _ ⟨z,rfl⟩
  · intro h z hz
    obtain ⟨w,rfl⟩ := hz
    exact h w

/-- The chosen subgroup preserves this same alternating line on every scheme
 test. No character-triviality or fixed-vector conclusion is asserted. -/
theorem alternatingLine_subgroup_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (q : X ⟶ H) :
    ∃ c : NaiveOrthogonal.globalRing X,
      (tensorPointArrays (jSub := jSub) (idealTensorDegree (jSub := jSub)) X
        (q ≫ jSub)).matrix.mulVec
          (alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X)) =
        c • alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X) := by
  letI := (inferInstance : IsClosedImmersion jSub.left)
  haveI : Mono (jSub) :=
    (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (jSub).left))
  apply (alternatingLine_stabilizer_allScheme (jSub := jSub) X _).mpr
  exact ⟨q,rfl,fun y hy => (cancel_mono _).mp hy⟩
/-- The one-dimensional subspace in the finite tensor carrier. -/
def alternatingLine : Submodule κ
    (tensorIndex (jSub := jSub) (idealTensorDegree (jSub := jSub)) → κ) :=
  Submodule.span κ {originalAlternatingVector (jSub := jSub)}

/-- The constructed subspace has exactly dimension one. -/
theorem alternatingLine_finrank : Module.finrank κ (alternatingLine (jSub := jSub)) = 1 :=
  finrank_span_singleton (originalAlternatingVector_ne_zero (jSub := jSub))

/-- In unnumbered tensor coordinates the same represented line has the
exact whole stabilizer. This is the determinant line inside the tensor power. -/
theorem alternatingVector_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∃ c : NaiveOrthogonal.globalRing X,
      (FiniteTensorMatrix.power _ (finitePointArrays (jSub := jSub) X p).matrix).mulVec
        (AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub))
          (NaiveOrthogonal.globalRing X) (finiteCoordinateBasis (jSub := jSub))) =
        c • AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub))
          (NaiveOrthogonal.globalRing X) (finiteCoordinateBasis (jSub := jSub))) ↔
    ∃! q : X ⟶ H, q ≫ jSub = p := by
  rw [← alternatingLine_stabilizer_allScheme (jSub := jSub) X p,
    tensorSchemeRepresentation_allScheme]
  exact (FiniteTensorMatrix.numbered_line_iff _ _).symm

/-- Every scalar preserving this same primitive vector is a unit,including
nonreduced and zero scalar rings. No invertibility premise on the scalar. -/
theorem alternatingVector_scalar_isUnit
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G)
    (c : NaiveOrthogonal.globalRing X)
    (hc : (FiniteTensorMatrix.power _ (finitePointArrays (jSub := jSub) X p).matrix).mulVec
        (AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub))
          (NaiveOrthogonal.globalRing X) (finiteCoordinateBasis (jSub := jSub))) =
        c • AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub))
          (NaiveOrthogonal.globalRing X) (finiteCoordinateBasis (jSub := jSub))) : IsUnit c :=
  AdaptedSubspace.scalarVector_scalar_isUnit _ _ _ _ _
    (finitePointArrays (jSub := jSub) X p).inverse_mul c hc

/-- The line character's scalar is unique over every receiving ring. -/
theorem alternatingVector_scalar_unique (T : Type u) [CommRing T] [Algebra κ T]
    (c e : T)
    (hce : c • AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub)) T
        (finiteCoordinateBasis (jSub := jSub)) =
      e • AdaptedSubspace.scalarVector (idealAdaptedCoordinates (jSub := jSub)) T
        (finiteCoordinateBasis (jSub := jSub))) : c = e :=
  AdaptedSubspace.scalarVector_scalar_unique _ _ _ c e hce

end LocalDensityMass.ClosedSubgroup
