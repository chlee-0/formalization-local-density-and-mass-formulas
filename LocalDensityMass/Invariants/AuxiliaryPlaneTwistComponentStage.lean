import LocalDensityMass.Invariants.HyperbolicGroupTransport
import LocalDensityMass.Geometry.Components.ComponentSchemes.IntegralComponentGeneration
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupFunctoriality

/-! Eq2a identifies the integral point at any stage with the image of its
terminal lift under the identity integral isometry. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Matrix
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction NaiveOrthogonal

universe u

attribute [local instance] Over.cartesianMonoidalCategory

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ]
  [charTwoκ : CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "Bound(" K ", " i ")" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D 0 ≤ i)
local notation "Stage(" K ", " i ")" =>
  affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D i))
section IdentityTransport

local instance stageGroup (i : ℕ) : GrpObj (Stage(L, i)) :=
  (L.geometricDilatationStage D i).group
local instance geometricGroup (i : ℕ) : GrpObj (L.geometricModelGroup D i) :=
  L.geometricGroupObject D i
local instance componentGroup (i : ℕ) : Group (L.geometricComponentGroup D i) :=
  L.componentGroupStructure D i

private theorem identity_naiveHom :
    integralIsometry_naiveHom (QuadraticMap.IsometryEquiv.refl L.Q) =
      𝟙 (Over.mk (projection L.gram)) := by
  let e : L.IntegralIsometry L := QuadraticMap.IsometryEquiv.refl L.Q
  let N := Over.mk (projection L.gram)
  letI : GrpObj N := groupObject L.gram
  apply (schemePointsMulEquiv L.gram N).injective
  rw [← Category.id_comp (integralIsometry_naiveHom e), integralIsometry_naiveHom_points]
  let p := schemePointsMulEquiv L.gram N (𝟙 N)
  change integralIsometry_naivePoint e p = p
  let c := e.toLinearEquiv.toLinearMap.toMatrix'.map (algebraMap A (globalRing N))
  let b := e.toLinearEquiv.symm.toLinearMap.toMatrix'.map (algebraMap A (globalRing N))
  have hlin : e.toLinearEquiv = LinearEquiv.refl A (Fin n → A) := rfl
  have hc : c = 1 := by
    dsimp only [c]
    rw [hlin, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hb : b = 1 := by
    dsimp only [b]
    rw [hlin, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  apply Point.ext
  · change c * p.matrix * b = p.matrix
    rw [hc, hb, Matrix.one_mul, Matrix.mul_one]
  · change c * p.inverse * b = p.inverse
    rw [hc, hb, Matrix.one_mul, Matrix.mul_one]

private theorem point_comparison (i : ℕ) (g : Point L.gram A) :
    L.integralIsometryPointHom D i g ≫ L.geometricDilatationSourceComparisonOver D i =
      affineMap (NaiveOrthogonal.lift L.gram g) := by
  rw [L.integralIsometryPointHom_coordinates]
  change affineMap (L.isometryAlgebraMap D i A g) ≫
    affineMap (L.geometricDilatationSourceCoordinateMap D i) = _
  rw [← affineMap_comp, L.isometryAlgebraMap_comparison]

private theorem identity_stage_integralPoint (i j : ℕ) (hi : Bound(L, i)) (g : Point L.gram A) :
    L.integralIsometryPointHom D i g ≫
      integralIsometry_stageHom D L (QuadraticMap.IsometryEquiv.refl L.Q) i j hi =
        L.integralIsometryPointHom D j g := by
  letI : Smooth (affine (A := A) A).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  apply (L.geometricDilatationSource_smoothSchemeHomEquiv D j (affine (A := A) A)).injective
  change (_ ≫ _) ≫ L.geometricDilatationSourceComparisonOver D j =
    _ ≫ L.geometricDilatationSourceComparisonOver D j
  rw [Category.assoc, integralIsometry_stageHom_comparison, identity_naiveHom L,
    Category.comp_id, point_comparison L D i g, point_comparison L D j g]

/-- A trivial integral component at a terminal stage remains trivial
at ANY requested stage, by the lift of the identity integral isometry. -/
theorem integralComponent_one_of_terminal (i j : ℕ) (hi : Bound(L, i))
    (g : Point L.gram A) (hg : L.integralIsometryComponentHom D i g = 1) :
    L.integralIsometryComponentHom D j g = 1 := by
  let d := geometricResidueMap (A := A) D
  let h : Stage(L, i) ⟶ Stage(L, j) :=
    integralIsometry_stageHom D L (QuadraticMap.IsometryEquiv.refl L.Q) i j hi
  let hK : L.geometricModelGroup D i ⟶ L.geometricModelGroup D j :=
    (Over.pullback d).map h
  letI : IsMonHom h :=
    integralIsometry_stageHom_isMonHom D L (QuadraticMap.IsometryEquiv.refl L.Q) i j hi
  letI : IsMonHom hK := Functor.map.instIsMonHom (F := Over.pullback d) _ _ _
  let f : L.geometricComponentGroup D i →* L.geometricComponentGroup D j := ComponentPointGroup.map hK
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  let a : Over.mk d ⟶ affine (A := A) A := affineMap (Algebra.ofId A (AlgebraicClosure κ))
  let p := L.integralIsometryGeometricHom D i g
  let q := L.integralIsometryGeometricHom D j g
  let P := ScalarFiber.pointsMulEquiv d (Stage(L, i))
  let Q := ScalarFiber.pointsMulEquiv d (Stage(L, j))
  have hn : Q (p ≫ hK) = P p ≫ h := by
    apply Over.OverMorphism.ext
    change (p.left ≫ hK.left) ≫ pullback.fst (Stage(L, j)).hom d =
      (p.left ≫ pullback.fst (Stage(L, i)).hom d) ≫ h.left
    have hf : hK.left ≫ pullback.fst (Stage(L, j)).hom d =
        pullback.fst (Stage(L, i)).hom d ≫ h.left := pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => p.left ≫ z) hf).trans (Category.assoc _ _ _).symm)
  have hp : p = P.symm (a ≫ L.integralIsometryPointHom D i g) := rfl
  have he : p ≫ hK = q := by
    apply Q.injective
    change Q (p ≫ hK) = Q (Q.symm (a ≫ L.integralIsometryPointHom D j g))
    rw [hn, hp, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, Category.assoc,
      identity_stage_integralPoint L D i j hi g]
  have hclass : f (L.integralIsometryComponentHom D i g) =
      L.integralIsometryComponentHom D j g := by
    change L.componentProjection D j (p ≫ hK) = L.componentProjection D j q
    exact congrArg (L.componentProjection D j) he
  rw [← hclass, hg, map_one]

end IdentityTransport

end LocalDensityMass.Manuscript.Section07
