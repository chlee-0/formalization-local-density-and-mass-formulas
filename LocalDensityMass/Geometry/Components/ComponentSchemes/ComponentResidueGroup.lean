import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Foundations.FlatDescent.ResidueCoordinateDescent
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSchemeGroup

/-! Same residue ring carries the pulled-back group.
Scalar and carrier projections remain literal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

abbrev componentResidueObject (m : ℕ) : Over (Spec (.of κ)) :=
  Over.mk (L.componentResidueProjection D m)

/-- The group pullback, with same A-reduction. -/
abbrev componentResiduePullback (m : ℕ) : Over (Spec (.of κ)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom D.reduction))).obj
    (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)

/-- Tensor-Spec/commutation isomorphism to same κ tensor_A carrier. -/
def componentResidueGroupIso (m : ℕ) :
    L.componentResiduePullback D m ≅ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra κ ((L.geometricDilatationStage D m).carrier ⊗[A] κ) :=
    Algebra.TensorProduct.rightAlgebra
  exact (GroupFiberNeighborhood.tensorOverIso (A := A) (L.geometricDilatationStage D m).carrier κ).trans
    (ComponentAffine.algebraIso (Algebra.TensorProduct.commRight A κ (L.geometricDilatationStage D m).carrier))

/-- Group on residue scheme, obtained from retained group. -/
def componentResidueGroupObject (m : ℕ) : GrpObj (L.componentResidueObject D m) := by
  letI : GrpObj (L.componentResiduePullback D m) :=
    Functor.grpObjObj (F := Over.pullback (Spec.map (CommRingCat.ofHom D.reduction)))
  exact GrpObj.ofIso (L.componentResidueGroupIso D m)

/-- Same comparison is now between the source and target group SCHEMES.
Group-morphism laws are not asserted by this definition. -/
def residueComponentGroupMap (m : ℕ) :
    L.componentResidueObject D m ⟶ L.componentTargetObject D m :=
  Over.homMk (L.residueComponentSchemeMap D m) (L.residueComponentSchemeMap_structure D m)

/-- The κ field test has EXACTLY the retained A-geometric structure map. -/
def residueFieldTestIso :
    Over.mk (geometricResidueMap (A := A) D) ≅
      Over.mk ((AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)).hom ≫
        Spec.map (CommRingCat.ofHom D.reduction)) := by
  have h : (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)).hom ≫
      Spec.map (CommRingCat.ofHom D.reduction) = geometricResidueMap (A := A) D := by
    exact (Spec.map_comp (CommRingCat.ofHom D.reduction)
      (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ)))).symm
  exact ScalarFiber.testMapIso _ _ h.symm

/-- MulEquiv from residue-group field tests to same geometric-group points. Both pullback projections and the A-map are used. -/
def residueFieldPointsMulEquiv (m : ℕ) :
    letI := L.componentResidueGroupObject D m
    letI := L.geometricGroupObject D m
    ((AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)) ⟶
      L.componentResidueObject D m) ≃*
        ComponentPointGroup.Points (L.geometricModelGroup D m) := by
  exact ScalarFiber.residueTestPointsMulEquiv
    (Spec.map (CommRingCat.ofHom D.reduction)) (geometricResidueMap (A := A) D)
    (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))
    (L.componentResidueObject D m) (L.componentResidueGroupIso D m)
    (residueFieldTestIso (A := A) D)

end LocalDensityMass.BasedLattice
