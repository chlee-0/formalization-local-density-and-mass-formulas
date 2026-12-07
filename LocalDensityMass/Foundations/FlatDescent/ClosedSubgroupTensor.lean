import LocalDensityMass.Foundations.Representations.TensorPowerSchemeRepresentation
import LocalDensityMass.Foundations.Representations.ClosedSubgroupRepresentation

/-! Finite coordinate tensor powers of the given closed-subgroup stabilizer
representation, with primitive alternating vectors and whole
translated determinant coordinates, including degree-zero cases. -/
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

local instance tensorGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance tensorCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jSub := jSub)) :=
  subgroupRepCarrierFinite (jSub := jSub)
abbrev tensorIndex (d : ℕ) :=
  FiniteTensorMatrix.Index (Module.finrank κ (finiteCoordinateCarrier (jSub := jSub))) d

/-- Finite coordinate tensor basis of the given carrier. -/
def tensorCoordinateBasis (d : ℕ) :
    Basis (Fin (Fintype.card (tensorIndex (jSub := jSub) d))) κ (tensorIndex (jSub := jSub) d → κ) :=
  TensorPowerScheme.basis (k := κ) _ d

/-- Group scheme representation in every tensor degree,
including the degree-zero line and empty carrier. -/
def tensorSchemeRepresentation (d : ℕ) : SchemeLinear.Representation
    (G) (tensorCoordinateBasis (jSub := jSub) d) :=
  TensorPowerScheme.representation _ d (finiteCoordinateBasis (jSub := jSub))
    (finiteSchemeRepresentation (jSub := jSub))

/-- The required degree is the dimension of same ideal space. -/
abbrev idealTensorDegree := Module.finrank κ (finiteIdealSpace (jSub := jSub))

/-- Ambient tensor representation at exactly dim(W), without a supplied
exterior representation, adapted basis, line or stabilizer certificate. -/
def idealTensorSchemeRepresentation : SchemeLinear.Representation
    (G)
      (tensorCoordinateBasis (jSub := jSub) (idealTensorDegree (jSub := jSub))) :=
  tensorSchemeRepresentation (jSub := jSub) (idealTensorDegree (jSub := jSub))

/-- Typed whole inverse-array point of the same-V representation. -/
def finitePointArrays
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Module.finrank κ (finiteCoordinateCarrier (jSub := jSub))))
      (Fin (Module.finrank κ (finiteCoordinateCarrier (jSub := jSub)))) κ) (NaiveOrthogonal.globalRing X) :=
  NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (finiteSchemeRepresentation (jSub := jSub)).morphism)

/-- Typed whole inverse-array point of the constructed tensor representation. -/
def tensorPointArrays (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Fintype.card (tensorIndex (jSub := jSub) d)))
      (Fin (Fintype.card (tensorIndex (jSub := jSub) d))) κ) (NaiveOrthogonal.globalRing X) :=
  NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (tensorSchemeRepresentation (jSub := jSub) d).morphism)

/-- Typed coefficient tensor power of the same whole point arrays. -/
def tensorPowerPointArrays (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Fintype.card (tensorIndex (jSub := jSub) d)))
      (Fin (Fintype.card (tensorIndex (jSub := jSub) d))) κ) (NaiveOrthogonal.globalRing X) :=
  TensorPowerScheme.point _ d (NaiveOrthogonal.globalRing X) (finitePointArrays (jSub := jSub) X p)

/-- Both arrays retain all entry products on every scheme test. -/
theorem tensorSchemeRepresentation_allScheme (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    tensorPointArrays (jSub := jSub) d X p = tensorPowerPointArrays (jSub := jSub) d X p :=
  TensorPowerScheme.representation_scheme_points _ d (finiteCoordinateBasis (jSub := jSub)) _ X p

/-- Translated primitive alternating generators have the entire determinant
minor coordinates of the same group point, on every scheme. -/
theorem tensorAlternatingCoordinates_allScheme (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G)
    (t i : tensorIndex (jSub := jSub) d) :
    (tensorPointArrays (jSub := jSub) d X p).matrix.mulVec
        (FiniteTensorMatrix.numberedAlternating t) (FiniteTensorMatrix.number _ d i) =
    ((finitePointArrays (jSub := jSub) X p).matrix.submatrix i t).det := by
  rw [tensorSchemeRepresentation_allScheme]
  exact FiniteTensorMatrix.numbered_mulVec_alternating _ t i

/-- The retained ordered coordinate of each injective alternating tuple is one
in every receiving algebra, including degree zero and characteristic two. -/
theorem tensorAlternatingPrimitive (d : ℕ)
    (T : Type u) [CommRing T] [Algebra κ T]
    (t : tensorIndex (jSub := jSub) d) (hj : Function.Injective t) :
    FiniteTensorMatrix.numberedAlternating (R := T) t (FiniteTensorMatrix.number _ d t) = 1 :=
  FiniteTensorMatrix.numberedAlternating_self t hj
/-- These are scalar extensions of the same residue field alternating vector,
not unrelated vectors chosen separately over receiving rings. -/
theorem tensorAlternatingScalar (d : ℕ)
    (T : Type u) [CommRing T] [Algebra κ T] (t : tensorIndex (jSub := jSub) d)
    (i : Fin (Fintype.card (tensorIndex (jSub := jSub) d))) :
    algebraMap κ T (FiniteTensorMatrix.numberedAlternating (R := κ) t i) =
      FiniteTensorMatrix.numberedAlternating (R := T) t i :=
  FiniteTensorMatrix.numberedAlternating_map (algebraMap κ T) t i
end LocalDensityMass.ClosedSubgroup
