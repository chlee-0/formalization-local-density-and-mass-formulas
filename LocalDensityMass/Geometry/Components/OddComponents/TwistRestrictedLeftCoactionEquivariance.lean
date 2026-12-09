import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedCoordinateAction
import LocalDensityMass.Geometry.Components.OddComponents.TwistLeftCoaction
import LocalDensityMass.Geometry.Components.OddComponents.TwistLeftCoactionScalarAlgebra

/-! Left multiplication on the identity group commutes with the
restricted semilinear action after quadratic residue extension. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

universe u

section Scalar

variable {k B H R : Type u} [CommRing k] [CommRing B] [CommRing H] [CommRing R]
  [Algebra k B] [Algebra k H] [Algebra k R]

/-- Semilinear translation commutes with a scalar-extended coaction when
translation on the acted-on factor commutes with the coaction. -/
theorem scalarLeftCoaction_comp_semilinear (c : R →ₐ[k] H ⊗[k] R)
    (σ : B →ₐ[k] B) (ρ : R →ₐ[k] R)
    (hc : c.comp ρ = (Algebra.TensorProduct.map (AlgHom.id k H) ρ).comp c) :
    (scalarLeftCoaction c).comp (Algebra.TensorProduct.map σ ρ) =
      (Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.map σ ρ)).comp
        (scalarLeftCoaction c) := by
  let j : R →ₐ[k] B ⊗[k] R := Algebra.TensorProduct.includeRight
  let i := AlgHom.id k H
  let f := Algebra.TensorProduct.map σ ρ
  have ht : (Algebra.TensorProduct.map i j).comp (Algebra.TensorProduct.map i ρ) =
      (Algebra.TensorProduct.map i f).comp (Algebra.TensorProduct.map i j) := by
    dsimp only [f, j]
    rw [← Algebra.TensorProduct.map_id_comp, ← Algebra.TensorProduct.map_id_comp,
      Algebra.TensorProduct.map_comp_includeRight]
  have hr : ((Algebra.TensorProduct.map i j).comp c).comp ρ =
      (Algebra.TensorProduct.map i f).comp ((Algebra.TensorProduct.map i j).comp c) := by
    rw [AlgHom.comp_assoc, hc, ← AlgHom.comp_assoc, ht, AlgHom.comp_assoc]
  apply Algebra.TensorProduct.ext'
  intro b x
  have hx := AlgHom.congr_fun hr x
  simp only [AlgHom.comp_apply, i, f] at hx
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    scalarLeftCoaction_tmul, map_mul, map_one]
  exact congrArg (((1 : H) ⊗ₜ[k] (σ b ⊗ₜ[k] (1 : R))) * ·) hx

end Scalar


section CoordinateAlgebra

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance restrictedEquivarianceQuotientRing : CommRing Q := inferInstance
local instance restrictedEquivarianceQuotientAlgebra : Algebra κ Q := inferInstance
local instance restrictedEquivarianceQuotientModule : Module κ Q := Algebra.toModule
local instance restrictedEquivarianceQuotientSelfTower : IsScalarTower κ κ Q :=
  ⟨fun r s x => (smul_smul r s x).symm⟩
local instance restrictedEquivarianceQuotientAlgebraSelfTower :
    @IsScalarTower κ κ Q (Algebra.toSMul : SMul κ κ)
      (Algebra.toSMul : SMul κ Q) (Algebra.toSMul : SMul κ Q) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance restrictedEquivarianceQuotientTensorRing : CommRing (Q ⊗[κ] Q) :=
  Algebra.TensorProduct.instCommRing
local instance restrictedEquivarianceQuotientTensorAlgebra : Algebra κ (Q ⊗[κ] Q) :=
  Algebra.TensorProduct.instAlgebra

set_option maxHeartbeats 600000 in
/-- The quadratic scalar extension of left multiplication on the identity group commutes with the restricted datum. -/
def twistRestrictedLeftCoactionEquivariant :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  let group := (M).identityKernelGroup D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) Q) := group
  let Δ := AffineEtaleReduction.comultiplication (A := κ) Q
  let σ := twistSigmaKappa τ κ
  let point := @twistIdentityPointBoundary A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  let ρ := @twistIdentityRightMulCoordinates A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  fun hm hR =>
    scalarLeftCoaction_comp_semilinear Δ σ (ρ hm hR)
      (@comultiplication_comp_rightMulCoordinates κ _ Q _ _ group (point hm hR))

end CoordinateAlgebra

end LocalDensityMass.BasedLattice
