import LocalDensityMass.Foundations.FlatDescent.ClosedSubgroupTensor
import LocalDensityMass.Foundations.Representations.TensorPowerSchemeRepresentation
import LocalDensityMass.Foundations.Representations.ClosedGaRepresentation

/-! Finite coordinate tensor powers of the given closed-Ga stabilizer
representation, with primitive alternating vectors and whole
translated determinant coordinates, including degree-zero cases. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosedGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [CharP κ 2]
local instance genericTensorGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]

local instance reusedTensorGaAffine : IsAffine (AdditiveGroupScheme.object κ).left :=
  inferInstanceAs (IsAffine (Spec _))

local instance tensorGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance tensorCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jGa := jGa)) :=
  gaRepCarrierFinite (jGa := jGa)
abbrev tensorIndex (d : ℕ) :=
  FiniteTensorMatrix.Index (Module.finrank κ (finiteCoordinateCarrier (jGa := jGa))) d

/-- Finite coordinate tensor basis of the given carrier. -/
def tensorCoordinateBasis (d : ℕ) :
    Basis (Fin (Fintype.card (tensorIndex (jGa := jGa) d))) κ (tensorIndex (jGa := jGa) d → κ) :=
  TensorPowerScheme.basis (k := κ) _ d

/-- Group scheme representation in every tensor degree,
including the degree-zero line and empty carrier. -/
def tensorSchemeRepresentation (d : ℕ) : SchemeLinear.Representation
    (G) (tensorCoordinateBasis (jGa := jGa) d) :=
  TensorPowerScheme.representation _ d (finiteCoordinateBasis (jGa := jGa))
    (finiteSchemeRepresentation (jGa := jGa))

/-- The required degree is the dimension of same ideal space. -/
abbrev idealTensorDegree := Module.finrank κ (finiteIdealSpace (jGa := jGa))

/-- Ambient tensor representation at exactly dim(W), without a supplied
exterior representation, adapted basis, line or stabilizer certificate. -/
def idealTensorSchemeRepresentation : SchemeLinear.Representation
    (G)
      (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa))) :=
  tensorSchemeRepresentation (jGa := jGa) (idealTensorDegree (jGa := jGa))

/-- Typed whole inverse-array point of the same-V representation. -/
def finitePointArrays
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Module.finrank κ (finiteCoordinateCarrier (jGa := jGa))))
      (Fin (Module.finrank κ (finiteCoordinateCarrier (jGa := jGa)))) κ) (NaiveOrthogonal.globalRing X) :=
  NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (finiteSchemeRepresentation (jGa := jGa)).morphism)

/-- Typed whole inverse-array point of the constructed tensor representation. -/
def tensorPointArrays (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Fintype.card (tensorIndex (jGa := jGa) d)))
      (Fin (Fintype.card (tensorIndex (jGa := jGa) d))) κ) (NaiveOrthogonal.globalRing X) :=
  NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (tensorSchemeRepresentation (jGa := jGa) d).morphism)

/-- Typed coefficient tensor power of the same whole point arrays. -/
def tensorPowerPointArrays (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Fintype.card (tensorIndex (jGa := jGa) d)))
      (Fin (Fintype.card (tensorIndex (jGa := jGa) d))) κ) (NaiveOrthogonal.globalRing X) :=
  TensorPowerScheme.point _ d (NaiveOrthogonal.globalRing X) (finitePointArrays (jGa := jGa) X p)

/-- Both arrays retain all entry products on every scheme test. -/
theorem tensorSchemeRepresentation_allScheme (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    tensorPointArrays (jGa := jGa) d X p = tensorPowerPointArrays (jGa := jGa) d X p := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.tensorSchemeRepresentation_allScheme (jSub := jGa) d X p

/-- Translated primitive alternating generators have the entire determinant
minor coordinates of the same group point, on every scheme. -/
theorem tensorAlternatingCoordinates_allScheme (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G)
    (j i : tensorIndex (jGa := jGa) d) :
    (tensorPointArrays (jGa := jGa) d X p).matrix.mulVec
        (FiniteTensorMatrix.numberedAlternating j) (FiniteTensorMatrix.number _ d i) =
    ((finitePointArrays (jGa := jGa) X p).matrix.submatrix i j).det := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.tensorAlternatingCoordinates_allScheme (jSub := jGa) d X p j i

/-- The retained ordered coordinate of each injective alternating tuple is one
in every receiving algebra, including degree zero and characteristic two. -/
theorem tensorAlternatingPrimitive (d : ℕ)
    (T : Type u) [CommRing T] [Algebra κ T]
    (j : tensorIndex (jGa := jGa) d) (hj : Function.Injective j) :
    FiniteTensorMatrix.numberedAlternating (R := T) j (FiniteTensorMatrix.number _ d j) = 1 := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.tensorAlternatingPrimitive (jSub := jGa) d T j hj

/-- These are scalar extensions of the same residue field alternating vector,
not unrelated vectors chosen separately over receiving rings. -/
theorem tensorAlternatingScalar (d : ℕ)
    (T : Type u) [CommRing T] [Algebra κ T] (j : tensorIndex (jGa := jGa) d)
    (i : Fin (Fintype.card (tensorIndex (jGa := jGa) d))) :
    algebraMap κ T (FiniteTensorMatrix.numberedAlternating (R := κ) j i) =
      FiniteTensorMatrix.numberedAlternating (R := T) j i := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.tensorAlternatingScalar (jSub := jGa) d T j i

end LocalDensityMass.ClosedGa
