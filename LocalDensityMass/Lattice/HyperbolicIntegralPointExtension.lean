import LocalDensityMass.Lattice.HyperbolicModelExtension
import LocalDensityMass.Geometry.Components.ComponentSchemes.IntegralComponentGeneration

/-! Integral points and their geometric components under the finite-family extension. -/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (t : Fin k → ℕ)
variable (mL mM : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)

local notation "M" => multiHyperbolicSum D L t
local notation "e" => L.hyperbolicModelExtension D t mL mM hmL
local notation "d" => geometricResidueMap (A := A) D

set_option maxRecDepth 1024
set_option maxHeartbeats 800000

private theorem integralPointLift_naive (m : ℕ) (g : NaiveOrthogonal.Point L.gram A) :
    L.stageNaivePoint D m (L.integralIsometryPointHom D m g) = g := by
  rw [integralIsometryPointHom_coordinates]
  change NaiveOrthogonal.represented L.gram
    ((coordinates (L.geometricDilatationStage D m).carrier
      (affineMap (L.isometryAlgebraMap D m A g))).comp
      (L.geometricDilatationSourceCoordinateMap D m)) = g
  rw [coordinates_affineMap, isometryAlgebraMap_comparison, NaiveOrthogonal.represented_lift]

/-- The integral lift of an extended point is the extension of its lift. -/
theorem hyperbolicModelExtension_integralPoint (g : NaiveOrthogonal.Point L.gram A) :
    L.integralIsometryPointHom D mL g ≫ e =
      (M).integralIsometryPointHom D mM (L.hyperbolicNaivePoint D t g) := by
  letI : Smooth (affine (A := A) A).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject (M).gram
  let x := L.integralIsometryPointHom D mL g
  let y := (M).integralIsometryPointHom D mM (L.hyperbolicNaivePoint D t g)
  apply ((M).geometricDilatationSource_smoothSchemeHomEquiv D mM (affine (A := A) A)).injective
  apply (NaiveOrthogonal.affinePointsMulEquiv (M).gram A).injective
  have h : (M).stageNaivePoint D mM (x ≫ e) = (M).stageNaivePoint D mM y :=
    (L.hyperbolicModelExtension_naivePoint D t mL mM hmL x).trans
      ((congrArg (L.hyperbolicNaivePoint D t) (L.integralPointLift_naive D mL g)).trans
        ((M).integralPointLift_naive D mM (L.hyperbolicNaivePoint D t g)).symm)
  exact ((M).stageNaivePoint_eq_affinePoints D mM (x ≫ e)).symm.trans
    (h.trans ((M).stageNaivePoint_eq_affinePoints D mM y))

/-- Geometric pullback of the finite-family integral model extension. -/
def hyperbolicGeometricExtension :
    L.geometricModelGroup D mL ⟶ (M).geometricModelGroup D mM :=
  (Over.pullback d).map e

local notation "eK" => L.hyperbolicGeometricExtension D t mL mM hmL

theorem hyperbolicGeometricExtension_isMonHom :
    letI := L.geometricGroupObject D mL
    letI := (M).geometricGroupObject D mM
    IsMonHom eK := by
  letI := L.geometricGroupObject D mL
  letI := (M).geometricGroupObject D mM
  letI := L.hyperbolicModelExtension_isMonHom D t mL mM hmL
  change IsMonHom ((Over.pullback d).map e)
  infer_instance

/-- Geometric reduction of integral points commutes with the same extension. -/
theorem hyperbolicGeometricExtension_integralPoint
    (g : NaiveOrthogonal.Point L.gram A) :
    L.integralIsometryGeometricHom D mL g ≫ eK =
      (M).integralIsometryGeometricHom D mM (L.hyperbolicNaivePoint D t g) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  let G := affine (A := A) (L.geometricDilatationStage D mL).carrier
  let H := affine (A := A) ((M).geometricDilatationStage D mM).carrier
  let p := L.integralIsometryGeometricHom D mL g
  let x := L.integralIsometryPointHom D mL g
  let y := (M).integralIsometryPointHom D mM (L.hyperbolicNaivePoint D t g)
  let a : Over.mk d ⟶ affine (A := A) A := affineMap (Algebra.ofId A (AlgebraicClosure κ))
  let P := ScalarFiber.pointsMulEquiv d G
  let Q := ScalarFiber.pointsMulEquiv d H
  have hn : Q (p ≫ eK) = P p ≫ e := by
    apply Over.OverMorphism.ext
    change (p.left ≫ ((Over.pullback d).map e).left) ≫ pullback.fst H.hom d =
      (p.left ≫ pullback.fst G.hom d) ≫ (e).left
    have hf : ((Over.pullback d).map e).left ≫ pullback.fst H.hom d =
        pullback.fst G.hom d ≫ (e).left := pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => p.left ≫ f) hf).trans (Category.assoc _ _ _).symm)
  have hp : p = P.symm (a ≫ x) := rfl
  apply Q.injective
  change Q (p ≫ eK) = Q (Q.symm (a ≫ y))
  rw [hn, hp, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, Category.assoc,
    L.hyperbolicModelExtension_integralPoint D t mL mM hmL g]

/-- The group homomorphism on the ambient geometric components. -/
def hyperbolicGeometricComponentHom :
    letI := L.componentGroupStructure D mL
    letI := (M).componentGroupStructure D mM
    L.geometricComponentGroup D mL →* (M).geometricComponentGroup D mM := by
  letI := L.geometricGroupObject D mL
  letI := (M).geometricGroupObject D mM
  letI := L.hyperbolicGeometricExtension_isMonHom D t mL mM hmL
  exact ComponentPointGroup.map eK

/-- The ambient geometric component arrow evaluates on the extended integral point. -/
theorem hyperbolicGeometricComponentHom_integralPoint
    (g : NaiveOrthogonal.Point L.gram A) :
    L.hyperbolicGeometricComponentHom D t mL mM hmL
      (L.integralIsometryComponentHom D mL g) =
      (M).integralIsometryComponentHom D mM (L.hyperbolicNaivePoint D t g) := by
  change (M).componentProjection D mM
      (L.integralIsometryGeometricHom D mL g ≫ eK) =
    (M).componentProjection D mM
      ((M).integralIsometryGeometricHom D mM (L.hyperbolicNaivePoint D t g))
  exact congrArg ((M).componentProjection D mM)
    (L.hyperbolicGeometricExtension_integralPoint D t mL mM hmL g)

end LocalDensityMass.BasedLattice
