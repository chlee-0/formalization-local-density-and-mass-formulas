import LocalDensityMass.Geometry.Smoothening.AffineHopfSubalgebraBasic
import LocalDensityMass.Foundations.HopfAlgebras.RightInvariantAffineComultiplication
import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupCoalgebra

/-! Whole Hopf laws of the same invariant algebra, reflected through its coordinate inclusion. No quotient, finite generation or reducedness is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.RightInvariantAffine
universe u
variable {k : Type u} [Field k]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)
local instance hopfCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G)) := AffineFieldFlat.coordinateGroup G

omit hN [GrpObj H] [IsMonHom j] [IsAffine H.left] in
/-- The same unit coefficients are precisely the restricted ambient counit. -/
theorem unitAlgebra_coordinates : unitAlgebra j =
    (AffineEtaleReduction.counit (A := k) (NaiveOrthogonal.globalRing G)).comp (invariants j).val := by
  letI : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
  have he : (1 : AffineEtaleReduction.affine (A := k) k ⟶ G) ≫ projection j =
      ((1 : AffineEtaleReduction.affine (A := k) k ⟶ G) ≫ (ComponentAffine.globalIso G).hom) ≫
        AffineEtaleReduction.affineMap (invariants j).val :=
    (congrArg (fun f => (1 : AffineEtaleReduction.affine (A := k) k ⟶ G) ≫ f)
      (projection_expression j)).trans (Category.assoc _ _ _).symm
  calc
    unitAlgebra j = AffineEtaleReduction.coordinates (invariants j)
        (((1 : AffineEtaleReduction.affine (A := k) k ⟶ G) ≫ (ComponentAffine.globalIso G).hom) ≫
          AffineEtaleReduction.affineMap (invariants j).val) := congrArg _ he
    _ = (AffineEtaleReduction.counit (A := k) (NaiveOrthogonal.globalRing G)).comp
        (invariants j).val := by
      rw [MonObj.one_comp, AffineGlobalCoordinates.coordinates_postcomp]
      rfl

include hN
omit [IsAffine H.left] in
/-- The same inverse coefficients are precisely the restricted ambient antipode. -/
theorem inverseAlgebra_ambient : (invariants j).val.comp (inverseAlgebra j hN) =
    (AffineEtaleReduction.coinverse (A := k) (NaiveOrthogonal.globalRing G)).comp (invariants j).val := by
  rw [inverseAlgebra_coordinates]
  have hi : AffineEtaleReduction.affineMap (AlgHom.id k (NaiveOrthogonal.globalRing G)) =
      𝟙 (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G)) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  letI : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
  have he := AffineGlobalCoordinates.point_coordinates ((𝟙 G)⁻¹)
    (AlgHom.id k (NaiveOrthogonal.globalRing G))
  rw [hi, Category.id_comp, GrpObj.comp_inv, Category.comp_id,
    GrpObj.inv_comp, Iso.inv_hom_id, AlgHom.id_comp] at he
  exact congrArg (fun f => f.comp (invariants j).val) he.symm
end LocalDensityMass.RightInvariantAffine

