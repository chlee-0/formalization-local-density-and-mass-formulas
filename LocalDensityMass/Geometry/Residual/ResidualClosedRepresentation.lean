import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateGroupEmbedding
import LocalDensityMass.Geometry.Residual.ResidualCoordinateCoaction

/-! The same U has a faithful closed GL group-scheme embedding.
Its geometric matrix points retain the proved exact two-power nilpotence. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineCoordinateModel
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] (E : Over (NaiveOrthogonal.Base (A := k)))
  [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom]
attribute [local instance] coordinateGroup coordinateFinite

abbrev dimension := AffineFiniteCoordinate.dimension (k := k) (NaiveOrthogonal.globalRing E)
abbrev glObject := AffineFiniteCoordinate.glObject (k := k) (NaiveOrthogonal.globalRing E)
local instance glGroup : GrpObj (glObject k E) := NaiveOrthogonal.groupObject _

/-- Universal coordinates are genuinely surjective for the scheme. -/
theorem glCoordinates_surjective : Function.Surjective
    (AffineFiniteCoordinate.glCoordinates (k := k) (NaiveOrthogonal.globalRing E)) :=
  AffineFiniteCoordinate.glCoordinates_surjective (k := k) _

/-- The group scheme maps to the represented GL of its coordinate carrier. -/
def glMorphism : E ⟶ glObject k E :=
  (ComponentAffine.globalIso E).hom ≫ AffineFiniteCoordinate.glMorphism (k := k) (NaiveOrthogonal.globalRing E)

theorem glMorphism_closed : IsClosedImmersion (glMorphism k E).left := by
  letI := AffineFiniteCoordinate.glMorphism_closed (k := k) (NaiveOrthogonal.globalRing E)
  change IsClosedImmersion (_ ≫ _)
  infer_instance

theorem glMorphism_isMonHom : IsMonHom (glMorphism k E) := by
  letI : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso _
  letI := AffineFiniteCoordinate.glMorphism_isMonHom (k := k) (NaiveOrthogonal.globalRing E)
  exact CategoryTheory.instIsMonHomComp _ _

/-- Both matrix arrays on every algebra test are the same earlier finite action. -/
theorem glMorphism_points (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ glMorphism k E) =
      AffineFiniteCoordinate.matrixPoint (k := k) (NaiveOrthogonal.globalRing E) T (pointCoordinates k E T p) := by
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T)
    (Category.assoc p (ComponentAffine.globalIso E).hom
      (AffineFiniteCoordinate.glMorphism (k := k) (NaiveOrthogonal.globalRing E))).symm).trans
    (AffineFiniteCoordinate.glMorphism_points (k := k)
      (NaiveOrthogonal.globalRing E) T (p ≫ (ComponentAffine.globalIso E).hom))

/-- Faithfulness holds on every scheme test, from the closed immersion. -/
def glTestPoints (X : Over (NaiveOrthogonal.Base (A := k))) : (X ⟶ E) →* (X ⟶ glObject k E) := by
  letI := glMorphism_isMonHom k E
  exact { toFun p := p ≫ glMorphism k E
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }

theorem glTestPoints_injective (X : Over (NaiveOrthogonal.Base (A := k))) :
    Function.Injective (glTestPoints k E X) := by
  letI := glMorphism_closed k E
  letI : Mono (glMorphism k E).left := inferInstance
  letI : Mono (glMorphism k E) := Over.mono_of_mono_left _
  intro p q hpq
  exact (cancel_mono (glMorphism k E)).mp hpq

/-- Matrices of the same representation, with no newly chosen field spaces. -/
def matrixOperators (T : Type u) [CommRing T] [Algebra k T] :
    (AffineEtaleReduction.affine (A := k) T ⟶ E) →*
      Matrix (Fin (dimension k E)) (Fin (dimension k E)) T :=
  (LinearMap.toMatrixAlgEquiv ((AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing E)).baseChange T)).toMonoidHom.comp
    (representation k E T)

theorem matrixOperators_spec (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    matrixOperators k E T p = (NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ glMorphism k E)).matrix := by
  rw [glMorphism_points]
  rfl
end LocalDensityMass.AffineCoordinateModel

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance closedSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance closedSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance closedSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

abbrev reducedKernelGLDimension := AffineCoordinateModel.dimension κ (L.residualReducedKernelObject D m hm)
abbrev reducedKernelGLObject := AffineCoordinateModel.glObject κ (L.residualReducedKernelObject D m hm)
local instance closedTargetGroup : GrpObj (L.reducedKernelGLObject D m hm) := NaiveOrthogonal.groupObject _

/-- U constructs a closed general-linear group morphism. -/
def reducedKernelGLMorphism : L.residualReducedKernelObject D m hm ⟶ L.reducedKernelGLObject D m hm :=
  AffineCoordinateModel.glMorphism κ _

theorem reducedKernelGLMorphism_closed : IsClosedImmersion (L.reducedKernelGLMorphism D m hm).left :=
  AffineCoordinateModel.glMorphism_closed κ _

theorem reducedKernelGLMorphism_isMonHom : IsMonHom (L.reducedKernelGLMorphism D m hm) :=
  AffineCoordinateModel.glMorphism_isMonHom κ _

/-- Faithful group homs on every scheme test, without a field/reducedness restriction. -/
def reducedKernelGLTestPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.residualReducedKernelObject D m hm) →* (X ⟶ L.reducedKernelGLObject D m hm) :=
  AffineCoordinateModel.glTestPoints κ _ X

theorem reducedKernelGLTestPoints_injective (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Injective (L.reducedKernelGLTestPoints D m hm X) :=
  AffineCoordinateModel.glTestPoints_injective κ _ X

/-- Represented matrices retain all finite coaction coefficients. -/
def reducedKernelGLMatrices (T : Type u) [CommRing T] [Algebra κ T] :
    (AffineEtaleReduction.affine (A := κ) T ⟶ L.residualReducedKernelObject D m hm) →*
      Matrix (Fin (L.reducedKernelGLDimension D m hm)) (Fin (L.reducedKernelGLDimension D m hm)) T :=
  AffineCoordinateModel.matrixOperators κ _ T

theorem reducedKernelGLMatrices_spec (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.residualReducedKernelObject D m hm) :
    L.reducedKernelGLMatrices D m hm T p =
      (NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ L.reducedKernelGLMorphism D m hm)).matrix :=
  AffineCoordinateModel.matrixOperators_spec κ _ T p

/-- Exact geometric two-power order gives GL MATRIX unipotence. -/
theorem reducedKernelGLMatrices_unipotent
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ r : ℕ, orderOf x = 2^r ∧
      (L.reducedKernelGLMatrices D m hm K x-1)^(2^r) = 0 ∧
      IsNilpotent (L.reducedKernelGLMatrices D m hm K x-1) :=
  L.reducedKernelPoint_representation_unipotent D m hm K
    (Matrix (Fin (L.reducedKernelGLDimension D m hm)) (Fin (L.reducedKernelGLDimension D m hm)) K)
    (L.reducedKernelGLMatrices D m hm K) x
end LocalDensityMass.BasedLattice
