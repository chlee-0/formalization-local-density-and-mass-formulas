import LocalDensityMass.Foundations.Representations.FaithfulCoordinateRationalRepresentation
import LocalDensityMass.Foundations.FlatDescent.SelfTensorGroup
import LocalDensityMass.Foundations.Unipotence.UnitriangularEmbeddingCriterionBasic
import LocalDensityMass.Foundations.HopfAlgebras.CoactionTriangularMatrices
import LocalDensityMass.Foundations.Unipotence.GeometricUnitriangularGroupFactor

/-! Universal rational unipotence constructs a closed unitriangular
group embedding for every affine finite-type group over ANY field. The same
finite coordinate coaction, quotient flags and old coordinate factor are used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom]
local instance unipotentCoordinateGroupTail : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)) :=
  AffineCoordinateModel.coordinateGroup k E
local instance unipotentCoordinateFiniteTail : Algebra.FiniteType k (NaiveOrthogonal.globalRing E) :=
  AffineCoordinateModel.coordinateFinite k E
local instance unipotentSelfGroup : GrpObj (AffineEtaleReduction.affine (A := k) (k ⊗[k] NaiveOrthogonal.globalRing E)) :=
  LeftTensorGroup.groupObject (k := k) _ k

/-- Both entire universal matrices become unitriangular over the base field. This is a whole algebra equation, including the zero-space case. -/
theorem unipotent_coordinate_unitriangular_data (hE : IsUnipotent E) :
    ∃ N : ℕ, ∃ b : Basis (Fin N) k (AffineCoordinateModel.space k E),
      Unitriangular.entries (AffineFiniteCoordinate.geometricGLPoint (k := k)
        (NaiveOrthogonal.globalRing E) k (b.baseChange k)).matrix ∧
      Unitriangular.entries (AffineFiniteCoordinate.geometricGLPoint (k := k)
        (NaiveOrthogonal.globalRing E) k (b.baseChange k)).inverse := by
  obtain ⟨N,b,hb⟩ := unipotent_coordinate_adapted_basis k E hE
  exact ⟨N,b,AffineFiniteCoordinate.coaction_self_tensor_entries (k := k)
    (NaiveOrthogonal.globalRing E) b hb⟩

/-- Universal rational unipotence constructs an OWN CLOSED group factor with
its exact old universal GL triangle. No embedding/equivalence certificate,
receiving reducedness, characteristic or perfectness premise is received. -/
theorem unipotent_closed_group_factor (hE : IsUnipotent E) :
    ∃ N : ℕ, ∃ b : Basis (Fin N) k (AffineCoordinateModel.space k E),
      ∃ f : E ⟶ Unitriangular.object k N, IsClosedImmersion f.left ∧
      (letI := Unitriangular.groupObject k N; IsMonHom f) ∧
      f ≫ Unitriangular.inclusion k N = (ComponentAffine.globalIso E).hom ≫
        (LeftTensorGroup.selfIso (k := k) (NaiveOrthogonal.globalRing E)).hom ≫
        AffineEtaleReduction.affineMap (NaiveOrthogonal.lift 0
          (AffineFiniteCoordinate.geometricGLPoint (k := k)
            (NaiveOrthogonal.globalRing E) k (b.baseChange k))) := by
  obtain ⟨N,b,h⟩ := unipotent_coordinate_unitriangular_data k E hE
  let R := NaiveOrthogonal.globalRing E
  let e := (ComponentAffine.globalIso E).trans (LeftTensorGroup.selfIso (k := k) R)
  let f := AffineFiniteCoordinate.unitriangularMorphism (k := k) R k (b.baseChange k) h
  letI := Unitriangular.groupObject k N
  refine ⟨N,b,e.hom ≫ f,?_,?_,?_⟩
  · letI := AffineFiniteCoordinate.unitriangularMorphism_closed (k := k) R k (b.baseChange k) h
    change IsClosedImmersion (_ ≫ _)
    infer_instance
  · letI : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso _
    letI := LeftTensorGroup.selfIso_isMonHom (k := k) R
    letI : IsMonHom e.hom := CategoryTheory.instIsMonHomComp _ _
    letI := AffineFiniteCoordinate.unitriangularMorphism_isMonHom (k := k) R k (b.baseChange k) h
    exact CategoryTheory.instIsMonHomComp _ _
  · rw [Category.assoc,AffineFiniteCoordinate.unitriangularMorphism_factor]
    rfl

/-- The forward Milne criterion is PROVED through the same universal rational
representation definition and embedding formulation, over ANY field. -/
theorem closed_unitriangular_embedding_of_unipotent (hE : IsUnipotent E) :
    Unitriangular.HasClosedGroupEmbedding E := by
  obtain ⟨N,b,f,hf,hg,_⟩ := unipotent_closed_group_factor k E hE
  exact ⟨N,f,hf,hg⟩
end LocalDensityMass.SchemeLinear
