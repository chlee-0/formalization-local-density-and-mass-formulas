import LocalDensityMass.Geometry.Components.OddComponents.TwistInvolutionPoint
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelGroupCore
import LocalDensityMass.Foundations.LatticeTheory.EvenIntegralWord

/-! The identity-component step in `lem:auxiliary-plane-twist`.

Let M = multiHyperbolicSum D L t and let R be the same involution point
`twistInvolutionNaivePoint D L t`.
* The smooth integral-model lift of R at stage m is the image of R under the point equivalence (`integralIsometryPointHom`); it is the same eq2a algebra map of R,
 it agrees with the smooth-test lift, and it squares to one.
* The κ-residue of R is the residue point (`integralResiduePoint`); it is
 the same smooth residue point hom of R and it squares to one.
* At a terminal stage hm, an explicit trivial component class [R] = 1 in the same
 component group (`integralIsometryComponentHom`) makes the Pi value of the
 residue trivial. The residue then factors uniquely through the identity-kernel group scheme
 `identityKernelObject`; the factor satisfies the inclusion triangle and the square-one
 law in that group, which is smooth and geometrically connected.
The factorization uses completeness, the terminal-stage hypothesis hm,
and the trivial component class [R] = 1. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ)

local instance twistIdentityResidueGroup :
    GrpObj ((multiHyperbolicSum D L t).componentResidueObject D m) :=
  (multiHyperbolicSum D L t).componentResidueGroupObject D m
local instance twistIdentityTargetGroup :
    GrpObj ((multiHyperbolicSum D L t).componentTargetObject D m) :=
  (multiHyperbolicSum D L t).componentTargetGroup D m
local instance twistIdentityKernelGroup :
    GrpObj ((multiHyperbolicSum D L t).identityKernelObject D m) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistIdentityComponentGroup :
    Group ((multiHyperbolicSum D L t).geometricComponentGroup D m) :=
  (multiHyperbolicSum D L t).componentGroupStructure D m
local instance twistIdentityPiMonHom :
    IsMonHom ((multiHyperbolicSum D L t).residueComponentGroupMap D m) :=
  (multiHyperbolicSum D L t).residueComponentGroupMap_isMonHom D m

/-- The smooth integral-model lift of the same involution R at stage m. -/
def twistInvolutionIntegralLift :
    AffineEtaleReduction.affine (A := A) A ⟶
      AffineEtaleReduction.affine (A := A)
        ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier :=
  (multiHyperbolicSum D L t).integralIsometryPointHom D m (twistInvolutionNaivePoint D L t)

/-- The lift is the same eq2a algebra map of R. -/
theorem twistInvolutionIntegralLift_coordinates :
    twistInvolutionIntegralLift D L t m =
      AffineEtaleReduction.affineMap
        ((multiHyperbolicSum D L t).isometryAlgebraMap D m A (twistInvolutionNaivePoint D L t)) :=
  (multiHyperbolicSum D L t).integralIsometryPointHom_coordinates D m _

/-- The lift agrees with the smooth-test lift of R on the smooth A-algebra A. -/
theorem twistInvolutionIntegralLift_eq_smooth :
    twistInvolutionIntegralLift D L t m =
      (multiHyperbolicSum D L t).smoothIsometryPointHom D A m (twistInvolutionNaivePoint D L t) :=
  (twistInvolutionIntegralLift_coordinates D L t m).trans
    ((multiHyperbolicSum D L t).smoothIsometryPointHom_coordinates D A m _).symm

/-- The square-one law of R holds for its integral-model lift. -/
theorem twistInvolutionIntegralLift_mul_self :
    twistInvolutionIntegralLift D L t m * twistInvolutionIntegralLift D L t m = 1 := by
  change (multiHyperbolicSum D L t).integralIsometryPointHom D m (twistInvolutionNaivePoint D L t) *
      (multiHyperbolicSum D L t).integralIsometryPointHom D m (twistInvolutionNaivePoint D L t) = 1
  rw [← map_mul, twistInvolutionNaivePoint_mul_self, map_one]

/-- The κ-residue of the same involution R in the residue group. -/
def twistInvolutionResidue :
    AffineEtaleReduction.affine (A := κ) κ ⟶
      (multiHyperbolicSum D L t).componentResidueObject D m :=
  (multiHyperbolicSum D L t).integralResiduePoint D m (twistInvolutionNaivePoint D L t)

/-- The residue is the same smooth residue point hom applied to R (reduction A → κ). -/
theorem twistInvolutionResidue_eq_pointHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    twistInvolutionResidue D L t m =
      (multiHyperbolicSum D L t).smoothResiduePointHom D A m (Algebra.ofId A κ)
        (twistInvolutionNaivePoint D L t) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact ((multiHyperbolicSum D L t).smoothResiduePointHom_coordinates D A m
    (Algebra.ofId A κ) (twistInvolutionNaivePoint D L t)).symm

/-- The square-one law of R holds for its κ-residue. -/
theorem twistInvolutionResidue_mul_self :
    twistInvolutionResidue D L t m * twistInvolutionResidue D L t m = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have hmul := (multiHyperbolicSum D L t).smoothResidueEvaluation_points_mul D A m
    (Algebra.ofId A κ) (twistInvolutionNaivePoint D L t) (twistInvolutionNaivePoint D L t)
  have hone := (multiHyperbolicSum D L t).smoothResidueEvaluation_points_one D A m
    (Algebra.ofId A κ)
  rw [twistInvolutionNaivePoint_mul_self] at hmul
  exact hmul.symm.trans hone

/-- At a terminal stage, the trivial component class [R] = 1 makes the Pi
value of the residue trivial. -/
theorem twistInvolutionResidue_pi_one
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    twistInvolutionResidue D L t m ≫ (multiHyperbolicSum D L t).identityPi D m = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have h1 := (multiHyperbolicSum D L t).integralResiduePoint_component D m hm
    (twistInvolutionNaivePoint D L t)
  have h0 := (multiHyperbolicSum D L t).integralResiduePoint_component D m hm 1
  rw [hR] at h1
  rw [map_one] at h0
  have hres1 : (multiHyperbolicSum D L t).integralResiduePoint D m 1 = 1 :=
    (multiHyperbolicSum D L t).smoothResidueEvaluation_points_one D A m (Algebra.ofId A κ)
  rw [hres1] at h0
  exact h1.trans (h0.symm.trans (MonObj.one_comp _))

/-- Under the same premises the residue factors UNIQUELY through the identity-kernel scheme. -/
theorem twistInvolutionResidue_unique_factor
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    ∃! q : AffineEtaleReduction.affine (A := κ) κ ⟶
        (multiHyperbolicSum D L t).identityKernelObject D m,
      q ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m = twistInvolutionResidue D L t m :=
  (multiHyperbolicSum D L t).identityKernel_unique_factor D m _
    (twistInvolutionResidue_pi_one D L t m hm hR)

/-- The κ-point of the identity-kernel group defined by the residue of R. -/
def twistIdentityPoint
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    AffineEtaleReduction.affine (A := κ) κ ⟶ (multiHyperbolicSum D L t).identityKernelObject D m :=
  ((multiHyperbolicSum D L t).identityKernelTestMulEquiv D m
    (AffineEtaleReduction.affine (A := κ) κ)).symm
      ⟨twistInvolutionResidue D L t m,
        MonoidHom.mem_ker.mpr (twistInvolutionResidue_pi_one D L t m hm hR)⟩

/-- The test equivalence sends the identity point back to the residue of R. -/
theorem twistIdentityPoint_val
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    (((multiHyperbolicSum D L t).identityKernelTestMulEquiv D m
      (AffineEtaleReduction.affine (A := κ) κ)) (twistIdentityPoint D L t m hm hR)).val =
        twistInvolutionResidue D L t m :=
  congrArg Subtype.val (MulEquiv.apply_symm_apply _ _)

/-- Inclusion triangle: the identity point maps to the residue of R. -/
theorem twistIdentityPoint_inclusion
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    twistIdentityPoint D L t m hm hR ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m =
      twistInvolutionResidue D L t m :=
  twistIdentityPoint_val D L t m hm hR

/-- Square-one law in the identity-kernel group. -/
theorem twistIdentityPoint_mul_self
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    twistIdentityPoint D L t m hm hR * twistIdentityPoint D L t m hm hR = 1 := by
  apply ((multiHyperbolicSum D L t).identityKernelTestMulEquiv D m
    (AffineEtaleReduction.affine (A := κ) κ)).injective
  rw [map_mul, map_one]
  apply Subtype.ext
  change (((multiHyperbolicSum D L t).identityKernelTestMulEquiv D m
      (AffineEtaleReduction.affine (A := κ) κ)) (twistIdentityPoint D L t m hm hR)).val *
    (((multiHyperbolicSum D L t).identityKernelTestMulEquiv D m
      (AffineEtaleReduction.affine (A := κ) κ)) (twistIdentityPoint D L t m hm hR)).val = 1
  rw [twistIdentityPoint_val]
  exact twistInvolutionResidue_mul_self D L t m

/-- At a terminal stage the identity point is a square-one point of the smooth, geometrically
connected identity-kernel group, and its inclusion is the residue of the same R. -/
theorem twistIdentityPoint_terminal
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    (Algebra.Smooth κ ((multiHyperbolicSum D L t).identityKernelRing D m) ∧
      ConnectedSpace (PrimeSpectrum
        (AlgebraicClosure κ ⊗[κ] (multiHyperbolicSum D L t).identityKernelRing D m))) ∧
    twistIdentityPoint D L t m hm hR ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m =
      twistInvolutionResidue D L t m ∧
    twistIdentityPoint D L t m hm hR * twistIdentityPoint D L t m hm hR = 1 :=
  ⟨(multiHyperbolicSum D L t).identityKernelGroup_terminalGeometry D m hm,
    twistIdentityPoint_inclusion D L t m hm hR, twistIdentityPoint_mul_self D L t m hm hR⟩

end LocalDensityMass.BasedLattice
