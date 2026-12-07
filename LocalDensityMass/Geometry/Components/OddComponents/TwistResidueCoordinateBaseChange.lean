import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedResidueDatum
import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedResiduePoint
import LocalDensityMass.Geometry.Smoothening.ResidueQuadraticSmoothLiftBasic
import LocalDensityMass.Geometry.Smoothening.SmoothResidueEvaluationNaturality
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAlgebraPointGroup

/-! Compare the integral and residue translations on the same
stage coordinate ring, using its comultiplication. -/
noncomputable section

open CategoryTheory IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u
section TensorComparison

variable (A K B C : Type u) [CommRing A] [CommRing K] [CommRing B] [CommRing C]
  [Algebra A K] [Algebra A B] [Algebra A C]

local instance twistScalarChangeRightAlgebra : Algebra K (B ⊗[A] K) := Algebra.TensorProduct.rightAlgebra

/-- Reassociate the quadratic coefficient and coordinate factors. -/
private def quadraticTwistTensorReassociation :
    (K ⊗[A] (B ⊗[A] C)) ≃ₐ[K] ((B ⊗[A] K) ⊗[K] (K ⊗[A] C)) :=
  (Algebra.TensorProduct.assoc A A K K B C).symm.trans
    ((Algebra.TensorProduct.congr (Algebra.TensorProduct.commRight A K B)
      (AlgEquiv.refl : C ≃ₐ[A] C)).trans
      (Algebra.TensorProduct.cancelBaseChange A K K (B ⊗[A] K) C).symm)

private theorem quadraticTwistTensorReassociation_tmul (a : K) (b : B) (c : C) :
    quadraticTwistTensorReassociation A K B C (a ⊗ₜ[A] (b ⊗ₜ[A] c)) =
      (b ⊗ₜ[A] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] c) := by
  simp only [quadraticTwistTensorReassociation, AlgEquiv.trans_apply,
    Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul,
    AlgEquiv.refl_toAlgHom, AlgHom.id_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  rfl

end TensorComparison

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ)

local notation "M" => multiHyperbolicSum D L t
local notation "R" => AffineEtaleReduction.GroupAlgebra.carrier (geometricDilatationStage (multiHyperbolicSum D L t) D m)
local notation "S" => componentResidueRing (multiHyperbolicSum D L t) D m

local instance twistScalarChangeResidueRing : CommRing S := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance twistScalarChangeResidueAlgebra : Algebra κ S := (M).componentResidueRingAlgebra D m
local instance twistScalarChangeResidueGroup : GrpObj (affine (A := κ) S) := (M).componentResidueGroupObject D m

/-- The right translation after reducing the integral coefficient. -/
theorem twistResidueRightMulCoordinates_baseChange_apply (f : R) :
    letI : Algebra A κ := D.reduction.toAlgebra
    twistResidueRightMulCoordinates D L t m ((1 : κ) ⊗ₜ[A] f) =
      (1 : κ) ⊗ₜ[A] rightMulCoordinates R (twistInvolutionIntegralLift D L t m) f := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A S := ((algebraMap κ S).comp D.reduction).toAlgebra
  letI : SMul A S := Algebra.toSMul
  letI : SMul κ S := Algebra.toSMul
  letI : IsScalarTower A κ S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eval := (M).residueEvaluationCarrierHom D m (T := S)
  let j : R →ₐ[A] S := eval (AlgHom.id κ S)
  let p : affine (A := κ) S ⟶ affine (A := κ) S := affineMap (AlgHom.id κ S)
  let r := twistInvolutionResidue D L t m
  let rA := twistInvolutionIntegralLift D L t m
  let g := twistInvolutionNaivePoint D L t
  let α : κ →ₐ[κ] S := Algebra.ofId κ S
  let v : A →ₐ[A] S := (D.residueReceivingMap α).comp (Algebra.ofId A κ)
  let rS : affine (A := κ) S ⟶ affine (A := κ) S := affineMap (Algebra.ofId κ S) ≫ r
  let rR : affine (A := A) R ⟶ affine (A := A) R := affineMap (Algebra.ofId A R) ≫ rA
  have hj (x : R) : j x = (1 : κ) ⊗ₜ[A] x :=
    (M).residueEvaluationCarrierHom_apply D m (AlgHom.id κ S) x
  have hrA : coordinates R rA = (M).isometryAlgebraMap D m A g := by
    change coordinates R (twistInvolutionIntegralLift D L t m) = _
    rw [twistInvolutionIntegralLift_coordinates, coordinates_affineMap]
  have hrR : coordinates R rR = (Algebra.ofId A R).comp (coordinates R rA) :=
    coordinates_comp R (Algebra.ofId A R) rA
  have hrS : coordinates S rS = (M).smoothResidueEvaluation D m v g := by
    change coordinates S (affineMap (Algebra.ofId κ S) ≫ affineMap
      ((M).smoothResidueEvaluation D m (Algebra.ofId A κ) g)) = _
    rw [coordinates_comp, coordinates_affineMap]
    exact (M).smoothResidueEvaluation_natural D m (Algebra.ofId A κ) g α
  have hright : eval (coordinates S rS) = j.comp (coordinates R rR) := by
    have hv : v = j.comp (Algebra.ofId A R) := Subsingleton.elim _ _
    calc
      eval (coordinates S rS) = eval ((M).smoothResidueEvaluation D m v g) :=
        congrArg eval hrS
      _ = v.comp ((M).isometryAlgebraMap D m A g) :=
        (M).smoothResidueEvaluation_carrier D m v g
      _ = j.comp (coordinates R rR) := by rw [hrR, hrA, hv, AlgHom.comp_assoc]
  have hp : eval (coordinates S p) = j := by
    rw [coordinates_affineMap]
  have hprod :
      eval (coordinates S (p * rS)) =
        (Algebra.TensorProduct.productMap (eval (coordinates S p))
          (eval (coordinates S rS))).comp (comultiplication (A := A) R) :=
    (M).residueEvaluationCarrierHom_mul D m p rS
  rw [hp, hright] at hprod
  have hρ : coordinates S (p * rS) = twistResidueRightMulCoordinates D L t m := by
    exact (coordinates_mul_point S r p).trans (by
      change (coordinates S (affineMap (AlgHom.id κ S))).comp (rightMulCoordinates S r) =
        rightMulCoordinates S r
      rw [coordinates_affineMap, AlgHom.id_comp])
  have hρA : rightMulCoordinates R rA =
      (Algebra.TensorProduct.productMap (AlgHom.id A R) (coordinates R rR)).comp
        (comultiplication (A := A) R) := by
    have h := coordinates_mul R (affineMap (AlgHom.id A R)) rR
    have hh := coordinates_mul_point R rA (affineMap (AlgHom.id A R))
    rw [coordinates_affineMap, AlgHom.id_comp] at hh
    rw [coordinates_affineMap] at h
    have sameProduct :
        Algebra.TensorProduct.lift (AlgHom.id A R) (coordinates R rR)
            (fun _ _ => Commute.all _ _) =
          Algebra.TensorProduct.productMap (AlgHom.id A R) (coordinates R rR) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.productMap_apply_tmul]
    rw [sameProduct] at h
    exact hh.symm.trans h
  have hpost :
      Algebra.TensorProduct.productMap j (j.comp (coordinates R rR)) =
        j.comp (Algebra.TensorProduct.productMap (AlgHom.id A R) (coordinates R rR)) := by
    simpa only [AlgHom.comp_id] using
      (ComponentAlgebra.productMap_postcompose j (AlgHom.id A R) (coordinates R rR)).symm
  rw [hρ, hpost, AlgHom.comp_assoc, ← hρA] at hprod
  rw [← hj]
  exact ((M).residueEvaluationCarrierHom_apply D m _ f).symm.trans
    (AlgHom.congr_fun hprod f)

variable (τ : A)

local notation "B" => TwistRing τ
local notation "Bκ" => TwistRing τ ⊗[A] κ

/-- The tensor comparison between reduction of the integral datum and the
residue group ring extended to the quadratic residue algebra. -/
def twistCoordinateScalarEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
    letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
    letI : CommRing (Bκ ⊗[κ] S) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Bκ ⊗[κ] S) := Algebra.TensorProduct.instAlgebra
    (κ ⊗[A] (B ⊗[A] R)) ≃ₐ[κ] (Bκ ⊗[κ] S) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] S) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] S) := Algebra.TensorProduct.instAlgebra
  exact quadraticTwistTensorReassociation A κ B R

theorem twistCoordinateScalarEquiv_tmul (a : κ) (b : B) (f : R) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
    letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
    letI : CommRing (Bκ ⊗[κ] S) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Bκ ⊗[κ] S) := Algebra.TensorProduct.instAlgebra
    twistCoordinateScalarEquiv D L t m τ (a ⊗ₜ[A] (b ⊗ₜ[A] f)) =
      (b ⊗ₜ[A] a) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[A] f) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] S) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] S) := Algebra.TensorProduct.instAlgebra
  exact quadraticTwistTensorReassociation_tmul A κ B R a b f

/-- The full residue action is the scalar change of the full integral action,
on the group rings and the same quadratic extension. -/
theorem twistResidueCoordinateAction_baseChange :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
    letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
    letI : CommRing (Bκ ⊗[κ] S) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Bκ ⊗[κ] S) := Algebra.TensorProduct.instAlgebra
    (twistResidueCoordinateAction D L t m τ).comp
        (twistCoordinateScalarEquiv D L t m τ).toAlgHom =
      (twistCoordinateScalarEquiv D L t m τ).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id κ κ)
          (latticeTwistCoordinateAction D L t m τ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] S) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] S) := Algebra.TensorProduct.instAlgebra
  let e := twistCoordinateScalarEquiv D L t m τ
  let lhs := (twistResidueCoordinateAction D L t m τ).comp e.toAlgHom
  let rhs := e.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id κ κ) (latticeTwistCoordinateAction D L t m τ))
  have hadd (x y : κ ⊗[A] (B ⊗[A] R))
      (hx : lhs x = rhs x) (hy : lhs y = rhs y) : lhs (x + y) = rhs (x + y) := by
    calc
      lhs (x + y) = lhs x + lhs y := lhs.map_add' x y
      _ = rhs x + rhs y := congrArg₂ (· + ·) hx hy
      _ = rhs (x + y) := (rhs.map_add' x y).symm
  change lhs = rhs
  apply AlgHom.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => exact hadd x y hx hy
  | tmul a z =>
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      exact hadd _ _ hx hy
    | tmul b f =>
      let ρ := rightMulCoordinates R (twistInvolutionIntegralLift D L t m)
      have hσ : twistSigmaKappa τ κ (b ⊗ₜ[A] a) = twistSigma τ b ⊗ₜ[A] a := by
        rw [twistSigmaKappa_apply, twistSigmaT, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hρ : twistResidueRightMulCoordinates D L t m ((1 : κ) ⊗ₜ[A] f) =
          (1 : κ) ⊗ₜ[A] ρ f :=
        twistResidueRightMulCoordinates_baseChange_apply D L t m f
      have hIntegral : latticeTwistCoordinateAction D L t m τ (b ⊗ₜ[A] f) =
          twistSigma τ b ⊗ₜ[A] ρ f :=
        Algebra.TensorProduct.map_tmul _ _ b f
      change twistResidueCoordinateAction D L t m τ
          (e (a ⊗ₜ[A] (b ⊗ₜ[A] f))) =
        e (Algebra.TensorProduct.map (AlgHom.id κ κ)
          (latticeTwistCoordinateAction D L t m τ) (a ⊗ₜ[A] (b ⊗ₜ[A] f)))
      rw [show e (a ⊗ₜ[A] (b ⊗ₜ[A] f)) = (b ⊗ₜ[A] a) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[A] f)
        from twistCoordinateScalarEquiv_tmul D L t m τ a b f,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hIntegral]
      change twistSigmaKappa τ κ (b ⊗ₜ[A] a) ⊗ₜ[κ]
          twistResidueRightMulCoordinates D L t m ((1 : κ) ⊗ₜ[A] f) =
        e (a ⊗ₜ[A] (twistSigma τ b ⊗ₜ[A] ρ f))
      rw [hσ, hρ]
      exact (twistCoordinateScalarEquiv_tmul D L t m τ a (twistSigma τ b) (ρ f)).symm

end LocalDensityMass.BasedLattice
