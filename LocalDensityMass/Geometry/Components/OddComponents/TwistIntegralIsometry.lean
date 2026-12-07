import LocalDensityMass.Geometry.Components.OddComponents.TwistIntegralDescendedPoint
import LocalDensityMass.Geometry.Components.OddComponents.TwistRingDescent

/-! The integral isometry in `lem:auxiliary-plane-twist`.

Let M = multiHyperbolicSum D L t, R the naive involution point and R_int its
integral lift at stage m.
* `stageNaivePoint`: a point x of the stage-m integral model over ANY A-algebra T gives the
  naive orthogonal point represented by coordinates(x) ∘ geometricDilatationSourceCoordinateMap (the
  same dilatation comparison).
* `stageNaivePoint_comp`, `stageNaivePoint_mul`: it is natural in algebra maps and
  multiplicative (the comparison is a group morphism, `geometricDilatationSourceComparison_isMonHom`;
  no smoothness of T is used).
* `stageNaivePoint_twistLift`: it sends R_int to R.
* `twistIntegralIsometry_exists`: under hm, hR and Tr(D.reduction τ) = 1, the lifted A-point φ of
  the same descended twist (`twistIntegralDescendedPoint_exists`) gives the B-point a_A of the
  integral model with σ(a_A)R_int = a_A. Its naive point a satisfies σ(a)R = a, so
  `twistDescent_isometry` gives an integral isometry e : M^τ → M with matrix a·P.
The isometry is tied to the same Lang point, φ and a. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

section Naive
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- The naive orthogonal point of an integral-model point over any A-algebra T. -/
def stageNaivePoint {T : Type u} [CommRing T] [Algebra A T]
    (x : AffineEtaleReduction.affine (A := A) T ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :
    NaiveOrthogonal.Point L.gram T :=
  NaiveOrthogonal.represented L.gram
    ((AffineEtaleReduction.coordinates (L.geometricDilatationStage D m).carrier x).comp
      (L.geometricDilatationSourceCoordinateMap D m))

/-- Naturality in algebra maps. -/
theorem stageNaivePoint_comp {T U : Type u} [CommRing T] [Algebra A T]
    [CommRing U] [Algebra A U] (f : T →ₐ[A] U)
    (x : AffineEtaleReduction.affine (A := A) T ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :
    L.stageNaivePoint D m (AffineEtaleReduction.affineMap f ≫ x) =
      NaiveOrthogonal.Point.mapHom L.gram f (L.stageNaivePoint D m x) := by
  change NaiveOrthogonal.represented L.gram
      ((AffineEtaleReduction.coordinates (L.geometricDilatationStage D m).carrier
        (AffineEtaleReduction.affineMap f ≫ x)).comp (L.geometricDilatationSourceCoordinateMap D m)) =
    (NaiveOrthogonal.represented L.gram
      ((AffineEtaleReduction.coordinates (L.geometricDilatationStage D m).carrier x).comp
        (L.geometricDilatationSourceCoordinateMap D m))).map L.gram f
  rw [AffineEtaleReduction.coordinates_comp, AlgHom.comp_assoc]
  exact NaiveOrthogonal.represented_natural L.gram f _

/-- The naive point is the scheme point of the same comparison, read through the naive
point equivalence. -/
theorem stageNaivePoint_eq_affinePoints {T : Type u} [CommRing T] [Algebra A T]
    (x : AffineEtaleReduction.affine (A := A) T ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :
    letI := NaiveOrthogonal.groupObject L.gram
    L.stageNaivePoint D m x =
      NaiveOrthogonal.affinePointsMulEquiv L.gram T (x ≫ L.geometricDilatationSourceComparisonOver D m) := by
  letI := NaiveOrthogonal.groupObject L.gram
  have h1 : x ≫ L.geometricDilatationSourceComparisonOver D m =
      NaiveOrthogonal.affinePoint L.gram
        ((AffineEtaleReduction.coordinates (L.geometricDilatationStage D m).carrier x).comp
          (L.geometricDilatationSourceCoordinateMap D m)) := by
    conv_lhs => rw [← AffineEtaleReduction.affineMap_coordinates (L.geometricDilatationStage D m).carrier x]
    exact (AffineEtaleReduction.affineMap_comp _ _).symm
  exact ((congrArg (NaiveOrthogonal.affinePointsMulEquiv L.gram T) h1).trans
    (NaiveOrthogonal.affinePointsMulEquiv_affinePoint L.gram _)).symm

/-- The naive point is multiplicative over every A-algebra. -/
theorem stageNaivePoint_mul {T : Type u} [CommRing T] [Algebra A T]
    (x y : AffineEtaleReduction.affine (A := A) T ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :
    L.stageNaivePoint D m (x * y) =
      L.stageNaivePoint D m x * L.stageNaivePoint D m y := by
  letI := NaiveOrthogonal.groupObject L.gram
  haveI := L.geometricDilatationSourceComparison_isMonHom D m
  rw [L.stageNaivePoint_eq_affinePoints D m (x * y), L.stageNaivePoint_eq_affinePoints D m x,
    L.stageNaivePoint_eq_affinePoints D m y]
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv L.gram T) (MonObj.mul_comp x y (L.geometricDilatationSourceComparisonOver D m))).trans
    (map_mul _ _ _)

end Naive

section Twist
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local instance twistIntegralIsometryZMod : Algebra (ZMod 2) κ := ZMod.algebra κ 2
local instance twistIntegralIsometryKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistIntegralIsometryKernelRing :
    CommRing ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistIntegralIsometryKernelAlgebra :
    Algebra κ ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistIntegralIsometryKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistIntegralIsometryKernelObjectGroup :
    GrpObj ((multiHyperbolicSum D L t).identityKernelObject D m) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m

/-- The naive point of the same integral lift is the same involution R. -/
theorem stageNaivePoint_twistLift :
    (multiHyperbolicSum D L t).stageNaivePoint D m (twistInvolutionIntegralLift D L t m) =
      twistInvolutionNaivePoint D L t := by
  change NaiveOrthogonal.represented (multiHyperbolicSum D L t).gram
      ((AffineEtaleReduction.coordinates ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
        (twistInvolutionIntegralLift D L t m)).comp
          ((multiHyperbolicSum D L t).geometricDilatationSourceCoordinateMap D m)) = _
  rw [twistInvolutionIntegralLift_coordinates, AffineEtaleReduction.coordinates_affineMap,
    isometryAlgebraMap_comparison, NaiveOrthogonal.represented_lift]

/-- The integral isometry M^τ → M from the lifted A-point of the same descended twist. -/
theorem twistIntegralIsometry_exists
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    letI := D.reduction.toAlgebra
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    letI : IsScalarTower A κ (TwistRing τ ⊗[A] κ) := twistRightScalarTower τ κ
    ∃ a : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
        (multiHyperbolicSum D L t).identityKernelObject D m,
      (multiHyperbolicSum D L t).identityKernelSchemeLang D m
          (AffineEtaleReduction.pointsMap (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)
            (residueEmbeddingKappa τ κ) a) =
        (multiHyperbolicSum D L t).identityKernelClosurePoint D m (twistIdentityPoint D L t m hm hR) ∧
      ∃ φ : latticeTwistDescendedRing D L t m τ →ₐ[A] A,
        ((latticeTwistFixedPointEquivT D L t m τ κ).symm ((Algebra.ofId A κ).comp φ)).1 =
          ResidueAffineGroup.pointsMulEquiv (A := A) (k := κ)
            ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
            (a ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m) ∧
        ∃ e : (multiTwistedSum D L t τ).IntegralIsometry (multiHyperbolicSum D L t),
          (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap).map (algebraMap A (TwistRing τ)) =
            ((multiHyperbolicSum D L t).stageNaivePoint D m
              ((latticeTwistFixedPointEquiv D L t m τ).symm φ).1).matrix * twistMatrixP D L t τ := by
  letI := D.reduction.toAlgebra
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A κ (TwistRing τ ⊗[A] κ) := twistRightScalarTower τ κ
  obtain ⟨a, hLang, φ, hφ⟩ := twistIntegralDescendedPoint_exists D L t m τ hm hR hτ
  have hb := ((latticeTwistFixedPointEquiv D L t m τ).symm φ).2
  change (AffineEtaleReduction.affineMap (twistSigma τ) ≫ ((latticeTwistFixedPointEquiv D L t m τ).symm φ).1) *
      (AffineEtaleReduction.affineMap (Algebra.ofId A (TwistRing τ)) ≫ twistInvolutionIntegralLift D L t m) =
    ((latticeTwistFixedPointEquiv D L t m τ).symm φ).1 at hb
  have ha := congrArg ((multiHyperbolicSum D L t).stageNaivePoint D m) hb
  rw [stageNaivePoint_mul, stageNaivePoint_comp, stageNaivePoint_comp,
    stageNaivePoint_twistLift] at ha
  obtain ⟨e, he⟩ := twistDescent_isometry D L t τ _ ha
  exact ⟨a, hLang, φ, hφ, e, he⟩

end Twist
end LocalDensityMass.BasedLattice
