import LocalDensityMass.Geometry.Components.OddComponents.TwistCoordinateAction
import LocalDensityMass.Geometry.Components.OddComponents.TwistLangRational

/-! The identity-component idempotent under the residue twist datum. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u
attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ)

local notation "M" => multiHyperbolicSum D L t
local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m

local instance restrictedDatumResidueRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing

local instance restrictedDatumResidueAlgebra : Algebra κ O :=
  (M).componentResidueRingAlgebra D m

local instance restrictedDatumResidueGroup : GrpObj ((M).componentResidueObject D m) :=
  (M).componentResidueGroupObject D m

local instance restrictedDatumAffineResidueGroup : GrpObj (affine (A := κ) O) :=
  (M).componentResidueGroupObject D m

local instance restrictedDatumTargetGroup : GrpObj ((M).componentTargetObject D m) :=
  (M).componentTargetGroup D m

local instance restrictedDatumComponentGroup : Group ((M).geometricComponentGroup D m) :=
  (M).componentGroupStructure D m

/-- Right translation by the residue of the twist involution. -/
def twistResidueRightMulCoordinates : O →ₐ[κ] O :=
  rightMulCoordinates O (twistInvolutionResidue D L t m)

set_option maxHeartbeats 1000000 in
/-- Right translation fixes the identity-component idempotent as
an element of the whole residue ring. -/
theorem twistResidueRightMulCoordinates_identityIdempotent
    (hm : (M).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (M).integralIsometryComponentHom D m (twistInvolutionNaivePoint D L t) = 1) :
    twistResidueRightMulCoordinates D L t m ((M).identityResidueIdempotent D m) =
      (M).identityResidueIdempotent D m := by
  let e := (M).identityResidueIdempotent D m
  let r : affine (A := κ) κ ⟶ affine (A := κ) O :=
    twistInvolutionResidue D L t m
  let ρ := twistResidueRightMulCoordinates D L t m
  let q := (M).identityKernelQuotient D m
  let inc : affine (A := κ) ((M).identityKernelRing D m) ⟶ affine (A := κ) O :=
    affineMap q
  let π : affine (A := κ) O ⟶ (M).componentTargetObject D m :=
    (M).identityPi D m
  letI : IsMonHom π := (M).residueComponentGroupMap_isMonHom D m
  let base := affineMap (Algebra.ofId κ ((M).identityKernelRing D m))
  have hmul := comp_rightMulHom O r (T := (M).identityKernelRing D m) inc
  have hbase : (base ≫ r) ≫ π = 1 :=
    (Category.assoc base r π).trans
      ((congrArg (fun f => base ≫ f) (twistInvolutionResidue_pi_one D L t m hm hR)).trans
        (MonObj.comp_one base))
  have hπ : (inc ≫ rightMulHom O r) ≫ π = 1 := by
    calc
      _ = (inc * (base ≫ r)) ≫ π :=
        congrArg (fun f : affine (A := κ) ((M).identityKernelRing D m) ⟶ affine (A := κ) O =>
          f ≫ π) hmul
      _ = (inc ≫ π) * ((base ≫ r) ≫ π) := MonObj.mul_comp _ _ _
      _ = 1 := by
        rw [hbase, mul_one]
        exact (M).identityKernelInclusion_identity D m
  have hq := ((M).identityKernel_point_iff D m (inc ≫ rightMulHom O r)).mp hπ
  change coordinates O (affineMap q ≫ rightMulHom O r) (1 - e) = 0 at hq
  rw [coordinates_comp, AlgHom.comp_apply] at hq
  change q (ρ (1 - e)) = 0 at hq
  have hker : ρ (1 - e) ∈ Ideal.span ({1 - e} : Set O) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hq
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hker
  have he : e * e = e := (M).identityResidueIdempotent_idem D m
  have hann : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have hprod : e * ρ e = e := by
    have hzero : e * ρ (1 - e) = 0 := by rw [hz, ← mul_assoc, hann, zero_mul]
    rw [map_sub, map_one, mul_sub, mul_one] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hρ : ρ (ρ e) = e :=
    DFunLike.congr_fun (rightMulCoordinates_comp_self O r
      (twistInvolutionResidue_mul_self D L t m)) e
  have hprod' := congrArg (fun x => ρ x) hprod
  rw [map_mul, hρ, mul_comm (ρ e) e, hprod] at hprod'
  exact hprod'.symm

variable (τ : A)

/-- The residue twist datum on the residue ring over the quadratic
residue algebra. -/
def twistResidueCoordinateAction :
    letI := D.reduction.toAlgebra
    letI : CommRing (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    letI : CommRing ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
    ((TwistRing τ ⊗[A] κ) ⊗[κ] O) →ₐ[κ] ((TwistRing τ ⊗[A] κ) ⊗[κ] O) :=
  letI := D.reduction.toAlgebra
  letI : CommRing (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  letI : CommRing ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  Algebra.TensorProduct.map (twistSigmaKappa τ κ) (twistResidueRightMulCoordinates D L t m)

/-- The component idempotent remains fixed under the full residue
datum after extending scalars. -/
theorem twistResidueCoordinateAction_identityIdempotent
    (hm : (M).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (M).integralIsometryComponentHom D m (twistInvolutionNaivePoint D L t) = 1) :
    letI := D.reduction.toAlgebra
    letI : CommRing (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    letI : CommRing ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
    twistResidueCoordinateAction D L t m τ
      ((1 : TwistRing τ ⊗[A] κ) ⊗ₜ[κ] (M).identityResidueIdempotent D m) =
      (1 : TwistRing τ ⊗[A] κ) ⊗ₜ[κ] (M).identityResidueIdempotent D m := by
  letI := D.reduction.toAlgebra
  letI : CommRing (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  letI : CommRing ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ ((TwistRing τ ⊗[A] κ) ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let σ := twistSigmaKappa τ κ
  let ρ := twistResidueRightMulCoordinates D L t m
  let e := (M).identityResidueIdempotent D m
  have hmap := Algebra.TensorProduct.map_tmul σ ρ (1 : TwistRing τ ⊗[A] κ) e
  exact hmap.trans
    (congrArg₂ (fun (b : TwistRing τ ⊗[A] κ) (x : O) => b ⊗ₜ[κ] x)
      (map_one σ) (twistResidueRightMulCoordinates_identityIdempotent D L t m hm hR))

end LocalDensityMass.BasedLattice
