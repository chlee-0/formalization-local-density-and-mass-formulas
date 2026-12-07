import LocalDensityMass.Foundations.Representations.PrimitiveLineCharacter
import LocalDensityMass.Foundations.Representations.AdditiveLineCharacter
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedGaLine

/-! The one-dimensional character of the given Ga alternating
line is trivial using Ga polynomial coordinates in characteristic two.
Its same constructed vector is fixed over every receiving algebra and scheme. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
universe u
namespace LocalDensityMass.ClosedGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [CharP κ 2]
local instance genericCharacterGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]

local instance characterGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance characterNGroup : GrpObj (AdditiveGroupScheme.object κ) :=
  AdditiveGroupScheme.groupObject κ
local instance characterNAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (AdditiveGroupScheme.Ring κ)) := AdditiveGroupScheme.groupObject κ
local instance characterInclusionHom : IsMonHom (jGa) :=
  (inferInstance : IsMonHom jGa)
local instance characterCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jGa := jGa)) :=
  gaRepCarrierFinite (jGa := jGa)

local instance characterTensorTargetGroup : GrpObj (Unitriangular.glObject κ
    (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa))))) :=
  NaiveOrthogonal.groupObject 0
local instance characterLineTargetGroup : GrpObj (Unitriangular.glObject κ 1) := NaiveOrthogonal.groupObject 0

/-- Restriction of the EXISTING tensor group representation. -/
def alternatingRestrictedRepresentation : SchemeLinear.Representation
    (AdditiveGroupScheme.object κ)
    (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa))) :=
  ⟨jGa ≫
    (idealTensorSchemeRepresentation (jGa := jGa)).morphism,CategoryTheory.instIsMonHomComp _ _⟩

/-- Primitive inverse-coordinate row in the tensor coordinates. -/
def alternatingPrimitiveRow :
    Fin (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa)))) → κ :=
  (FiniteTensorMatrix.numbered _ (AdaptedSubspace.backwardBasis
    (idealAdaptedCoordinates (jGa := jGa)) κ (finiteCoordinateBasis (jGa := jGa))))
    (FiniteTensorMatrix.number _ _ (idealAdaptedCoordinates (jGa := jGa)).tuple)

/-- The retained base-field primitive contraction is one. -/
theorem alternatingPrimitiveRow_pairing :
    dotProduct (alternatingPrimitiveRow (jGa := jGa))
      (alternatingLineCoordinates (jGa := jGa) κ) = 1 := by
  have he := congrFun (Matrix.submatrix_mulVec_equiv
    (FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (idealAdaptedCoordinates (jGa := jGa)) κ (finiteCoordinateBasis (jGa := jGa))))
    (alternatingLineCoordinates (jGa := jGa) κ)
    (FiniteTensorMatrix.number _ (idealTensorDegree (jGa := jGa))).symm
    (FiniteTensorMatrix.number _ (idealTensorDegree (jGa := jGa))).symm)
      (FiniteTensorMatrix.number _ _ (idealAdaptedCoordinates (jGa := jGa)).tuple)
  have hp : ((FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (idealAdaptedCoordinates (jGa := jGa)) κ
      (finiteCoordinateBasis (jGa := jGa)))).mulVec
      (alternatingLineCoordinates (jGa := jGa) κ ∘
        FiniteTensorMatrix.number _ (idealTensorDegree (jGa := jGa))))
      (idealAdaptedCoordinates (jGa := jGa)).tuple = 1 := by
    simpa only [alternatingLineCoordinates,Function.comp_def,
      Equiv.symm_apply_apply] using alternatingLine_primitive (jGa := jGa) κ
  simp only [Function.comp_apply,Equiv.symm_symm,Equiv.symm_apply_apply] at he
  simpa [alternatingPrimitiveRow,FiniteTensorMatrix.numbered,
    Matrix.submatrix,Matrix.of,Matrix.mulVec] using he.trans hp

/-- Scalar extension of ONE vector in every algebra. -/
theorem alternatingCoordinates_extend (T : Type u) [CommRing T] [Algebra κ T] :
    PrimitiveLine.extend T (alternatingLineCoordinates (jGa := jGa) κ) =
      alternatingLineCoordinates (jGa := jGa) T := by
  funext i
  exact alternatingLineCoordinates_scalar (jGa := jGa) T i

/-- All-algebra line preservation uses the Gamma(Spec T)-to-T
comparison, with no identification of those rings by definitional equality. -/
theorem alternatingRestricted_preserves (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ AdditiveGroupScheme.object κ) :
    ∃ c : T, (SchemeLinear.matrixPoints _
      (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
      (alternatingRestrictedRepresentation (jGa := jGa)) T p).matrix.mulVec
        (PrimitiveLine.extend T (alternatingLineCoordinates (jGa := jGa) κ)) =
      c • PrimitiveLine.extend T (alternatingLineCoordinates (jGa := jGa) κ) := by
  obtain ⟨c,hc⟩ := alternatingLine_subgroup_allScheme (jGa := jGa)
    (AffineEtaleReduction.affine (A := κ) T) p
  rw [← alternatingCoordinates_extend (jGa := jGa)
    (NaiveOrthogonal.globalRing (AffineEtaleReduction.affine (A := κ) T))] at hc
  refine ⟨NaiveOrthogonal.affineGlobalEquiv T c,?_⟩
  have he := PrimitiveLine.line_map (alternatingLineCoordinates (jGa := jGa) κ)
    (NaiveOrthogonal.affineGlobalEquiv T).toAlgHom _ c hc
  change (NaiveOrthogonal.affinePointsMulEquiv 0 T
    (p ≫ (jGa ≫
      (idealTensorSchemeRepresentation (jGa := jGa)).morphism))).matrix.mulVec _ = _
  have hcomp := Category.assoc p (jGa)
    (idealTensorSchemeRepresentation (jGa := jGa)).morphism
  exact (congrArg (fun z : AffineEtaleReduction.affine (A := κ) T ⟶ Unitriangular.glObject κ
      (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa)))) =>
    (NaiveOrthogonal.affinePointsMulEquiv 0 T z).matrix.mulVec
      (PrimitiveLine.extend T (alternatingLineCoordinates (jGa := jGa) κ))) hcomp.symm).trans he

/-- one-dimensional chosen Ga group scheme representation. -/
def alternatingLineCharacter : SchemeLinear.Representation
    (AdditiveGroupScheme.object κ) (Pi.basisFun κ (Fin 1)) :=
  PrimitiveLine.representation (AdditiveGroupScheme.Ring κ)
    (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
    (alternatingRestrictedRepresentation (jGa := jGa))
    (alternatingLineCoordinates (jGa := jGa) κ) (alternatingPrimitiveRow (jGa := jGa))
    (alternatingPrimitiveRow_pairing (jGa := jGa)) (alternatingRestricted_preserves (jGa := jGa))

/-- The genuine chosen Ga GROUP character itself is the trivial morphism. -/
theorem alternatingLineCharacter_morphism :
    (alternatingLineCharacter (jGa := jGa)).morphism =
      (1 : AdditiveGroupScheme.object κ ⟶ Unitriangular.glObject κ 1) := by
  letI : IsMonHom (alternatingLineCharacter (jGa := jGa)).morphism :=
    (alternatingLineCharacter (jGa := jGa)).isMonHom
  exact AdditiveLineCharacter.trivial _

/-- The coordinate character is trivial by reduced Ga coordinates in characteristic two. Every receiving algebra, including zero/nonreduced ones. -/
theorem alternatingLineCharacter_trivial (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ AdditiveGroupScheme.object κ) :
    PrimitiveLine.scalar (AdditiveGroupScheme.Ring κ)
      (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
      (alternatingRestrictedRepresentation (jGa := jGa))
      (alternatingLineCoordinates (jGa := jGa) κ) (alternatingPrimitiveRow (jGa := jGa)) T p = 1 := by
  have h := congrArg (fun z : AdditiveGroupScheme.object κ ⟶ Unitriangular.glObject κ 1 =>
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ z))
      (alternatingLineCharacter_morphism (jGa := jGa))
  have hunit : NaiveOrthogonal.affinePointsMulEquiv (0 : Matrix (Fin 1) (Fin 1) κ) T
      (p ≫ (1 : AdditiveGroupScheme.object κ ⟶ Unitriangular.glObject κ 1)) = 1 :=
    (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) (MonObj.comp_one p)).trans
      (map_one (NaiveOrthogonal.affinePointsMulEquiv 0 T))
  have h₀ := h.trans hunit
  have he := PrimitiveLine.representation_points (AdditiveGroupScheme.Ring κ)
    (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
    (alternatingRestrictedRepresentation (jGa := jGa))
    (alternatingLineCoordinates (jGa := jGa) κ) (alternatingPrimitiveRow (jGa := jGa))
    (alternatingPrimitiveRow_pairing (jGa := jGa))
    (alternatingRestricted_preserves (jGa := jGa)) T p
  change SchemeLinear.matrixPoints _ _ (alternatingLineCharacter (jGa := jGa)) T p = 1 at h₀
  exact congrArg (fun z : NaiveOrthogonal.Point (0 : Matrix (Fin 1) (Fin 1) κ) T => z.matrix 0 0)
    (he.symm.trans h₀)

/-- It is the same chosen vector that is fixed, over every algebra. -/
theorem alternatingVector_fixed (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ AdditiveGroupScheme.object κ) :
    (SchemeLinear.matrixPoints _
      (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
      (alternatingRestrictedRepresentation (jGa := jGa)) T p).matrix.mulVec
        (alternatingLineCoordinates (jGa := jGa) T) = alternatingLineCoordinates (jGa := jGa) T := by
  rw [← alternatingCoordinates_extend]
  rw [PrimitiveLine.eigen _ _ _ _ _
    (alternatingPrimitiveRow_pairing (jGa := jGa))
    (alternatingRestricted_preserves (jGa := jGa)),
    alternatingLineCharacter_trivial (jGa := jGa) T p,one_smul]

/-- Every scheme point fixes the same chosen tensor vector. No
geometry premise on the scheme or its entire global coordinate ring. -/
theorem alternatingVector_fixed_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ AdditiveGroupScheme.object κ) :
    (tensorPointArrays (jGa := jGa) (idealTensorDegree (jGa := jGa)) X
      (p ≫ jGa)).matrix.mulVec
        (alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X)) =
      alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X) := by
  have hh := alternatingVector_fixed (jGa := jGa) (NaiveOrthogonal.globalRing X)
    (AffineEtaleReduction.affineMap
      (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring κ) X p))
  have he := PrimitiveLine.matrixPoints_from_scheme (AdditiveGroupScheme.Ring κ)
    (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
    (alternatingRestrictedRepresentation (jGa := jGa)) X p
  have hfixed := (congrArg (fun z => z.matrix.mulVec
    (alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X))) he).symm.trans hh
  simpa only [tensorPointArrays,alternatingRestrictedRepresentation,Category.assoc,
    idealTensorSchemeRepresentation] using hfixed


end LocalDensityMass.ClosedGa
