import LocalDensityMass.Geometry.Components.OddComponents.TwistIdentityPointBoundary
import LocalDensityMass.Geometry.Components.OddComponents.TwistLangRational

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u
attribute [local instance] Over.cartesianMonoidalCategory

private theorem rightTranslationQuotient_comp {k R S : Type u}
    [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
    (q : R →ₐ[k] S) [IsMonHom (affineMap q)]
    (r : affine (A := k) k ⟶ affine (A := k) R)
    (s : affine (A := k) k ⟶ affine (A := k) S)
    (hs : s ≫ affineMap q = r) :
    (rightMulCoordinates S s).comp q = q.comp (rightMulCoordinates R r) := by
  have h : rightMulHom S s ≫ affineMap q = affineMap q ≫ rightMulHom R r := by
    calc
      _ = (𝟙 _ * (affineMap (Algebra.ofId k S) ≫ s)) ≫ affineMap q := rfl
      _ = affineMap q * (affineMap (Algebra.ofId k S) ≫ r) := by
        rw [MonObj.mul_comp, Category.id_comp, Category.assoc, hs]
      _ = _ := (comp_rightMulHom R r (affineMap q)).symm
  calc
    _ = coordinates R (rightMulHom S s ≫ affineMap q) := by
      simpa only [rightMulCoordinates, affineMap_coordinates, coordinates_affineMap] using
        (coordinates_comp R (coordinates S (rightMulHom S s)) (affineMap q)).symm
    _ = coordinates R (affineMap q ≫ rightMulHom R r) := congrArg (coordinates R) h
    _ = _ := coordinates_comp R q (rightMulHom R r)

private theorem tensorQuotient_comp {K B R S : Type u}
    [CommRing K] [CommRing B] [CommRing R] [CommRing S]
    [Algebra K B] [Algebra K R] [Algebra K S]
    (σ : B →ₐ[K] B) (q : R →ₐ[K] S) (f : R →ₐ[K] R) (g : S →ₐ[K] S)
    (h : g.comp q = q.comp f) :
    (Algebra.TensorProduct.map σ g).comp (Algebra.TensorProduct.map (AlgHom.id K B) q) =
      (Algebra.TensorProduct.map (AlgHom.id K B) q).comp (Algebra.TensorProduct.map σ f) := by
  rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
    AlgHom.comp_id, AlgHom.id_comp, h]

private theorem tensorAction_involutive {K B Q : Type u}
    [CommRing K] [CommRing B] [CommRing Q] [Algebra K B] [Algebra K Q]
    (σ : B →ₐ[K] B) (ρ : Q →ₐ[K] Q)
    (hσ : Function.Involutive σ) (hρ : Function.Involutive ρ) :
    Function.Involutive (Algebra.TensorProduct.map σ ρ) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x => simp only [Algebra.TensorProduct.map_tmul, hσ b, hρ x]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ)

local notation "M" => multiHyperbolicSum D L t
local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local instance : CommRing Q := inferInstance
local instance : Algebra κ Q := inferInstance

local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m
local instance : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance : Algebra κ O := (M).componentResidueRingAlgebra D m

/-- Use the translation with its dependent hypotheses. -/
def twistIdentityRightMulCoordinates :=
  @twistIdentityPointBoundaryRightMul A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m

set_option maxHeartbeats 600000 in
/-- Right translation on the quotient commutes with its coordinate projection. -/
def twistIdentityRightMulCoordinatesComp :=
  let point := @twistIdentityPointBoundary A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  let inclusion := @twistIdentityPoint_inclusion A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  let q : O →ₐ[κ] Q := (M).identityKernelQuotient D m
  let r : affine (A := κ) κ ⟶ affine (A := κ) O := twistInvolutionResidue D L t m
  let i := (M).identityKernelInclusion_isMonHom D m
  let naturality := @rightTranslationQuotient_comp κ O Q _ _ _ _ _
    ((M).componentResidueGroupObject D m) ((M).identityKernelGroup D m) q i r
  fun hm hR => naturality (point hm hR) (inclusion hm hR)

/-- The restricted action uses the quadratic residue automorphism and identity group. -/
def twistRestrictedCoordinateAction :=
  let ρ := @twistIdentityRightMulCoordinates A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  fun hm hR (τ : A) =>
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    Algebra.TensorProduct.map (twistSigmaKappa τ κ) (ρ hm hR)

set_option maxHeartbeats 600000 in
/-- The scalar-extended projection intertwines the full and restricted actions. -/
def twistRestrictedCoordinateActionComp :=
  let square := @twistIdentityRightMulCoordinatesComp A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  fun hm hR (τ : A) =>
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    tensorQuotient_comp (twistSigmaKappa τ κ) ((M).identityKernelQuotient D m)
      _ _ (square hm hR)

set_option maxHeartbeats 600000 in
/-- The restricted semilinear action squares to the identity on the whole quotient. -/
def twistRestrictedCoordinateActionInvolutive :=
  let point := @twistIdentityPointBoundary A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  let square := @twistIdentityPoint_mul_self A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  let group := (M).identityKernelGroup D m
  fun hm hR (τ : A) =>
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    let σ := twistSigmaKappa τ κ
    let ρ := @rightMulCoordinates κ _ Q _ _ group (point hm hR)
    let hσ : Function.Involutive σ := fun b => by
      rw [twistSigmaKappa_apply, twistSigmaKappa_apply, twistSigmaT_involutive]
    let hρ : Function.Involutive ρ := fun x =>
      AlgHom.congr_fun
        (@rightMulCoordinates_comp_self κ _ Q _ _ group (point hm hR) (square hm hR)) x
    tensorAction_involutive σ ρ hσ hρ

end LocalDensityMass.BasedLattice
