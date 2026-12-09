import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityAlternatingLine
import LocalDensityMass.Foundations.Representations.PrimitiveLineCharacter
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic

/-! one-dimensional character of the U0 alternating
line, its universal unipotent triviality and fixedness of the same vector.
All scalar and arbitrary-scheme coordinates remain represented arrays. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance kernelIdentityCharacterGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelIdentityCharacterNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance kernelIdentityCharacterNAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.reducedKernelIdentityRing D m hm)) := L.reducedKernelIdentityGroup D m hm
local instance kernelIdentityCharacterInclusionHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance kernelIdentityCharacterCarrierFinite : Module.Finite κ (L.u0FiniteCoordinateCarrier D m hm) :=
  L.repCarrierFinite D m hm

local instance kernelIdentityCharacterTensorTargetGroup : GrpObj (Unitriangular.glObject κ
    (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm)))) :=
  NaiveOrthogonal.groupObject 0
local instance kernelIdentityCharacterLineTargetGroup : GrpObj (Unitriangular.glObject κ 1) := NaiveOrthogonal.groupObject 0

/-- Restriction of the EXISTING tensor group representation. -/
def u0AlternatingRestrictedRepresentation : SchemeLinear.Representation
    (L.reducedKernelIdentityObject D m hm)
    (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm)) :=
  ⟨L.reducedKernelIdentityToIdentity D m hm ≫
    (L.u0IdealTensorSchemeRepresentation D m hm).morphism,CategoryTheory.instIsMonHomComp _ _⟩

/-- Primitive inverse-coordinate row in the tensor coordinates. -/
def u0AlternatingPrimitiveRow :
    Fin (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm))) → κ :=
  (FiniteTensorMatrix.numbered _ (AdaptedSubspace.backwardBasis
    (L.u0IdealAdaptedCoordinates D m hm) κ (L.u0FiniteCoordinateBasis D m hm)))
    (FiniteTensorMatrix.number _ _ (L.u0IdealAdaptedCoordinates D m hm).tuple)

/-- The retained base-field primitive contraction is one. -/
theorem u0AlternatingPrimitiveRow_pairing :
    dotProduct (L.u0AlternatingPrimitiveRow D m hm)
      (L.u0AlternatingLineCoordinates D m hm κ) = 1 := by
  have he := congrFun (Matrix.submatrix_mulVec_equiv
    (FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (L.u0IdealAdaptedCoordinates D m hm) κ (L.u0FiniteCoordinateBasis D m hm)))
    (L.u0AlternatingLineCoordinates D m hm κ)
    (FiniteTensorMatrix.number _ (L.u0IdealTensorDegree D m hm)).symm
    (FiniteTensorMatrix.number _ (L.u0IdealTensorDegree D m hm)).symm)
      (FiniteTensorMatrix.number _ _ (L.u0IdealAdaptedCoordinates D m hm).tuple)
  change (FiniteTensorMatrix.numbered _ (AdaptedSubspace.backwardBasis
    (L.u0IdealAdaptedCoordinates D m hm) κ (L.u0FiniteCoordinateBasis D m hm))).mulVec
      (L.u0AlternatingLineCoordinates D m hm κ)
      (FiniteTensorMatrix.number _ _ (L.u0IdealAdaptedCoordinates D m hm).tuple) = 1
  simpa [u0AlternatingPrimitiveRow,u0AlternatingLineCoordinates,
    FiniteTensorMatrix.numbered,Function.comp_def,L.u0AlternatingLine_primitive D m hm κ] using he

/-- Scalar extension of ONE vector in every algebra. -/
theorem u0AlternatingCoordinates_extend (T : Type u) [CommRing T] [Algebra κ T] :
    PrimitiveLine.extend T (L.u0AlternatingLineCoordinates D m hm κ) =
      L.u0AlternatingLineCoordinates D m hm T := by
  funext i
  exact L.u0AlternatingLineCoordinates_scalar D m hm T i

/-- All-algebra line preservation uses the Gamma(Spec T)-to-T
comparison, with no identification of those rings by definitional equality. -/
theorem u0AlternatingRestricted_preserves (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.reducedKernelIdentityObject D m hm) :
    ∃ c : T, (SchemeLinear.matrixPoints _
      (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
      (L.u0AlternatingRestrictedRepresentation D m hm) T p).matrix.mulVec
        (PrimitiveLine.extend T (L.u0AlternatingLineCoordinates D m hm κ)) =
      c • PrimitiveLine.extend T (L.u0AlternatingLineCoordinates D m hm κ) := by
  obtain ⟨c,hc⟩ := L.u0AlternatingLine_subgroup_allScheme D m hm
    (AffineEtaleReduction.affine (A := κ) T) p
  rw [← L.u0AlternatingCoordinates_extend D m hm
    (NaiveOrthogonal.globalRing (AffineEtaleReduction.affine (A := κ) T))] at hc
  refine ⟨NaiveOrthogonal.affineGlobalEquiv T c,?_⟩
  have he := PrimitiveLine.line_map (L.u0AlternatingLineCoordinates D m hm κ)
    (NaiveOrthogonal.affineGlobalEquiv T).toAlgHom _ c hc
  exact (congrArg (fun f : AffineEtaleReduction.affine (A := κ) T ⟶
      Unitriangular.glObject κ (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm))) =>
        (NaiveOrthogonal.affinePointsMulEquiv (A := κ) 0 T f).matrix.mulVec
          (PrimitiveLine.extend T (L.u0AlternatingLineCoordinates D m hm κ)))
    (Category.assoc p (L.reducedKernelIdentityToIdentity D m hm)
      (L.u0IdealTensorSchemeRepresentation D m hm).morphism).symm).trans he


/-- one-dimensional U0 group scheme representation. -/
def u0AlternatingLineCharacter : SchemeLinear.Representation
    (L.reducedKernelIdentityObject D m hm) (Pi.basisFun κ (Fin 1)) :=
  PrimitiveLine.representation (L.reducedKernelIdentityRing D m hm)
    (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
    (L.u0AlternatingRestrictedRepresentation D m hm)
    (L.u0AlternatingLineCoordinates D m hm κ) (L.u0AlternatingPrimitiveRow D m hm)
    (L.u0AlternatingPrimitiveRow_pairing D m hm) (L.u0AlternatingRestricted_preserves D m hm)

/-- The coordinate character is trivial by universal scheme
unipotence. Every receiving algebra, including zero/nonreduced ones. -/
theorem u0AlternatingLineCharacter_trivial (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.reducedKernelIdentityObject D m hm) :
    PrimitiveLine.scalar (L.reducedKernelIdentityRing D m hm)
      (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
      (L.u0AlternatingRestrictedRepresentation D m hm)
      (L.u0AlternatingLineCoordinates D m hm κ) (L.u0AlternatingPrimitiveRow D m hm) T p = 1 :=
  PrimitiveLine.scalar_trivial _ _ _ _ _
    (L.u0AlternatingPrimitiveRow_pairing D m hm) (L.u0AlternatingRestricted_preserves D m hm)
    (L.reducedKernelIdentity_unipotent D m hm) T p

/-- It is the same chosen vector that is fixed, over every algebra. -/
theorem u0AlternatingVector_fixed (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.reducedKernelIdentityObject D m hm) :
    (SchemeLinear.matrixPoints _
      (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
      (L.u0AlternatingRestrictedRepresentation D m hm) T p).matrix.mulVec
        (L.u0AlternatingLineCoordinates D m hm T) = L.u0AlternatingLineCoordinates D m hm T := by
  rw [← u0AlternatingCoordinates_extend]
  exact PrimitiveLine.vector_fixed _ _ _ _ _
    (L.u0AlternatingPrimitiveRow_pairing D m hm) (L.u0AlternatingRestricted_preserves D m hm)
    (L.reducedKernelIdentity_unipotent D m hm) T p

/-- Every scheme point fixes the same chosen tensor vector. No
geometry premise on the scheme or its entire global coordinate ring. -/
theorem u0AlternatingVector_fixed_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.reducedKernelIdentityObject D m hm) :
    (L.u0TensorPointArrays D m hm (L.u0IdealTensorDegree D m hm) X
      (p ≫ L.reducedKernelIdentityToIdentity D m hm)).matrix.mulVec
        (L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)) =
      L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X) := by
  have hh := L.u0AlternatingVector_fixed D m hm (NaiveOrthogonal.globalRing X)
    (AffineEtaleReduction.affineMap
      (NaiveOrthogonal.affineOverHomEquiv (L.reducedKernelIdentityRing D m hm) X p))
  have he := PrimitiveLine.matrixPoints_from_scheme (L.reducedKernelIdentityRing D m hm)
    (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
    (L.u0AlternatingRestrictedRepresentation D m hm) X p
  have hfixed := (congrArg (fun z => z.matrix.mulVec
    (L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X))) he).symm.trans hh
  exact (congrArg (fun f : X ⟶
      Unitriangular.glObject κ (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm))) =>
        (NaiveOrthogonal.schemePointsMulEquiv (A := κ) 0 X f).matrix.mulVec
          (L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)))
    (Category.assoc p (L.reducedKernelIdentityToIdentity D m hm)
      (L.u0IdealTensorSchemeRepresentation D m hm).morphism)).trans hfixed


/-- The U0 group character itself is the trivial morphism. -/
theorem u0AlternatingLineCharacter_morphism :
    (L.u0AlternatingLineCharacter D m hm).morphism =
      (1 : L.reducedKernelIdentityObject D m hm ⟶ Unitriangular.glObject κ 1) :=
  PrimitiveLine.morphism_trivial _ _ _ _ _
    (L.u0AlternatingPrimitiveRow_pairing D m hm) (L.u0AlternatingRestricted_preserves D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

end LocalDensityMass.BasedLattice
