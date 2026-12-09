import LocalDensityMass.Foundations.Representations.RationalQuotientRepresentation
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateMatrices
import LocalDensityMass.Geometry.Residual.ResidualCoordinateCoaction

/-! The finite coordinate coaction constructs its rational
representation, faithful operators and base-field adapted basis. The later
closed unitriangular group factor remains a separate application. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom]
local instance unipotentCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)) :=
  AffineCoordinateModel.coordinateGroup k E
local instance unipotentCoordinateFinite : Algebra.FiniteType k (NaiveOrthogonal.globalRing E) :=
  AffineCoordinateModel.coordinateFinite k E
/-- The same finite coordinate carrier has a rational representation,
with no faithfulness, coaction or group-law certificate received. -/
def coordinateRepresentation : Representation E
    (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing E)) :=
  RationalCoaction.representation E _ (AffineCoordinateModel.coaction k E)
    (AffineCoordinateModel.representation k E) (fun _ _ _ _ => rfl)

/-- Whole coordinate coaction, not only equality of field-point actions. -/
theorem coordinateRepresentation_coaction :
    coaction E _ (coordinateRepresentation k E) = AffineCoordinateModel.coaction k E :=
  RationalCoaction.representation_coaction _ _ _ _ _

/-- Universal unipotence constructs an adapted ordered basis on the same
faithful carrier, with every exact coaction prefix equation. -/
theorem unipotent_coordinate_adapted_basis (hE : IsUnipotent E) :
    ∃ N : ℕ, ∃ b : Basis (Fin N) k (AffineCoordinateModel.space k E),
      ∀ j : Fin N, TensorProduct.map
        (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
        (CoactionInvariants.defect (AffineCoordinateModel.coaction k E) (b j)) = 0 := by
  obtain ⟨N,b,hb⟩ := unipotent_adapted_basis E _ (coordinateRepresentation k E) hE
  rw [coordinateRepresentation_coaction] at hb
  exact ⟨N,b,hb⟩

/-- Every receiving-algebra operator is retained by the constructed
coordinate scheme representation. -/
theorem coordinateRepresentation_operators (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    operators E _ (coordinateRepresentation k E) T p =
      AffineCoordinateModel.representation k E T p :=
  RationalCoaction.representation_operators _ _ _ _ _ _ _

/-- Faithfulness holds on every receiving algebra, through the coordinate generators and the same whole coaction. -/
theorem coordinateRepresentation_operators_injective
    (T : Type u) [CommRing T] [Algebra k T] :
    Function.Injective (operators E _ (coordinateRepresentation k E) T) := by
  intro p q h
  apply AffineCoordinateModel.representation_injective k E T
  exact (coordinateRepresentation_operators k E T p).symm.trans
    (h.trans (coordinateRepresentation_operators k E T q))
end LocalDensityMass.SchemeLinear
