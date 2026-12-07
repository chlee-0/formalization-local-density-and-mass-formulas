import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedScheme

/-! The left coaction for the descended twist
P = Spec (latticeTwistDescendedRing D L t m τ) in `lem:auxiliary-plane-twist`.

Let O be the coordinate ring of an affine A-group with comultiplication Δ, r an A-point,
ρ = rightMulCoordinates O r, B = TwistRing τ and ι = σ ⊗ ρ on B ⊗[A] O.
* Left multiplication commutes with right multiplication by r: Δ ∘ ρ = (id ⊗ ρ) ∘ Δ
 (`comultiplication_comp_rightMulCoordinates`), from associativity of the group law.
* The base-changed left coaction c : B ⊗[A] O → O ⊗[A] (B ⊗[A] O), b ⊗ f ↦ Σ f₁ ⊗ (b ⊗ f₂)
 (`twistLeftCoaction`), i.e. The coordinate map of the left action G × G_B → G_B.
* Equivariance: c ∘ ι = (id_O ⊗ ι) ∘ c (`twistLeftCoaction_comp_action`). Hence every ι-fixed
 coordinate, i.e. Every element of S = (B ⊗[A] O)^ι, is sent to an (id_O ⊗ ι)-fixed element
 (`twistLeftCoaction_fixed`).
Source instance: the same integral-model stage O of M and the same integral lift R. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

section LeftRight
variable {A : Type u} [CommRing A] (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O)

/-- Left multiplication commutes with right multiplication by the A-point r:
Δ ∘ ρ = (id ⊗ ρ) ∘ Δ, read from (x · y) · r_T = x · (y · r_T). -/
theorem comultiplication_comp_rightMulCoordinates :
    (comultiplication (A := A) O).comp (rightMulCoordinates O r) =
      (Algebra.TensorProduct.map (AlgHom.id A O) (rightMulCoordinates O r)).comp
        (comultiplication (A := A) O) := by
  have h1 : affineMap (Algebra.TensorProduct.map (AlgHom.id A O) (rightMulCoordinates O r)) ≫
      affineMap (Algebra.TensorProduct.includeLeft : O →ₐ[A] O ⊗[A] O) =
      affineMap (Algebra.TensorProduct.includeLeft : O →ₐ[A] O ⊗[A] O) := by
    rw [← affineMap_comp, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]
  have h2 : affineMap (Algebra.TensorProduct.map (AlgHom.id A O) (rightMulCoordinates O r)) ≫
      affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] O ⊗[A] O) =
      affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] O ⊗[A] O) *
        (affineMap (Algebra.ofId A (O ⊗[A] O)) ≫ r) := by
    rw [← affineMap_comp, Algebra.TensorProduct.map_comp_includeRight, affineMap_comp,
      rightMulCoordinates, affineMap_coordinates, comp_rightMulHom]
  calc (comultiplication (A := A) O).comp (rightMulCoordinates O r)
      = coordinates O ((affineMap (Algebra.TensorProduct.includeLeft : O →ₐ[A] O ⊗[A] O) *
          affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] O ⊗[A] O)) *
          (affineMap (Algebra.ofId A (O ⊗[A] O)) ≫ r)) :=
        (coordinates_mul_point O r _).symm
    _ = coordinates O
          ((affineMap (Algebra.TensorProduct.map (AlgHom.id A O) (rightMulCoordinates O r)) ≫
              affineMap (Algebra.TensorProduct.includeLeft : O →ₐ[A] O ⊗[A] O)) *
            (affineMap (Algebra.TensorProduct.map (AlgHom.id A O) (rightMulCoordinates O r)) ≫
              affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] O ⊗[A] O))) := by
        rw [h1, h2, mul_assoc]
    _ = coordinates O
          (affineMap (Algebra.TensorProduct.map (AlgHom.id A O) (rightMulCoordinates O r)) ≫
            (affineMap (Algebra.TensorProduct.includeLeft : O →ₐ[A] O ⊗[A] O) *
              affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] O ⊗[A] O))) := by
        rw [MonObj.comp_mul]
    _ = (Algebra.TensorProduct.map (AlgHom.id A O) (rightMulCoordinates O r)).comp
          (comultiplication (A := A) O) :=
        coordinates_comp O _ _

end LeftRight

section Twist
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)

/-- The O-part of the left coaction: f ↦ Σ f₁ ⊗ (1 ⊗ f₂). -/
def twistLeftCoactionRight : O →ₐ[A] O ⊗[A] (TwistRing τ ⊗[A] O) :=
  (Algebra.TensorProduct.map (AlgHom.id A O)
    (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)).comp
      (comultiplication (A := A) O)

/-- The base-changed left coaction c : B ⊗[A] O → O ⊗[A] (B ⊗[A] O), b ⊗ f ↦ Σ f₁ ⊗ (b ⊗ f₂). -/
def twistLeftCoaction : TwistRing τ ⊗[A] O →ₐ[A] O ⊗[A] (TwistRing τ ⊗[A] O) :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeRight : TwistRing τ ⊗[A] O →ₐ[A] O ⊗[A] (TwistRing τ ⊗[A] O)).comp
      Algebra.TensorProduct.includeLeft)
    (twistLeftCoactionRight O τ) (fun _ _ => Commute.all _ _)

theorem twistLeftCoaction_tmul (b : TwistRing τ) (f : O) :
    twistLeftCoaction O τ (b ⊗ₜ[A] f) =
      ((1 : O) ⊗ₜ[A] (b ⊗ₜ[A] (1 : O))) * twistLeftCoactionRight O τ f := by
  rw [twistLeftCoaction, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The O-part intertwines ρ with id ⊗ ι. -/
theorem twistLeftCoactionRight_comp_rightMul :
    (twistLeftCoactionRight O τ).comp (rightMulCoordinates O r) =
      (Algebra.TensorProduct.map (AlgHom.id A O) (twistCoordinateAction O r τ)).comp
        (twistLeftCoactionRight O τ) := by
  rw [twistLeftCoactionRight, AlgHom.comp_assoc, comultiplication_comp_rightMulCoordinates,
    ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_id_comp,
    ← Algebra.TensorProduct.map_id_comp, twistCoordinateAction,
    Algebra.TensorProduct.map_comp_includeRight]

/-- **Equivariance.** c ∘ ι = (id_O ⊗ ι) ∘ c. -/
theorem twistLeftCoaction_comp_action :
    (twistLeftCoaction O τ).comp (twistCoordinateAction O r τ) =
      (Algebra.TensorProduct.map (AlgHom.id A O) (twistCoordinateAction O r τ)).comp
        (twistLeftCoaction O τ) := by
  apply Algebra.TensorProduct.ext'
  intro b f
  have hf := congrArg (fun φ : O →ₐ[A] O ⊗[A] (TwistRing τ ⊗[A] O) => φ f)
    (twistLeftCoactionRight_comp_rightMul O r τ)
  simp only [AlgHom.comp_apply] at hf ⊢
  rw [twistCoordinateAction_tmul, twistLeftCoaction_tmul, twistLeftCoaction_tmul, map_mul, hf,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, twistCoordinateAction_tmul, map_one]

/-- Every ι-fixed coordinate (an element of S = (B ⊗[A] O)^ι) is sent by the left coaction to an
(id_O ⊗ ι)-fixed element. -/
theorem twistLeftCoaction_fixed (s : TwistRing τ ⊗[A] O)
    (hs : twistCoordinateAction O r τ s = s) :
    Algebra.TensorProduct.map (AlgHom.id A O) (twistCoordinateAction O r τ)
        (twistLeftCoaction O τ s) = twistLeftCoaction O τ s := by
  have h := congrArg (fun φ : TwistRing τ ⊗[A] O →ₐ[A] O ⊗[A] (TwistRing τ ⊗[A] O) => φ s)
    (twistLeftCoaction_comp_action O r τ)
  simp only [AlgHom.comp_apply, hs] at h
  exact h.symm

/-- The left coaction restricted to the descended ring S. -/
theorem twistLeftCoaction_descended (s : twistDescendedRing O r τ) :
    Algebra.TensorProduct.map (AlgHom.id A O) (twistCoordinateAction O r τ)
        (twistLeftCoaction O τ (s : TwistRing τ ⊗[A] O)) =
      twistLeftCoaction O τ (s : TwistRing τ ⊗[A] O) :=
  twistLeftCoaction_fixed O r τ s s.2

end Twist

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

/-- For the same integral-model stage of M and the same integral lift R, the left coaction sends
every coordinate of the same descended ring S (P = Spec S) to an (id ⊗ ι)-fixed element. -/
theorem twistLeftCoaction_dilatation_descended (s : latticeTwistDescendedRing D L t m τ) :
    Algebra.TensorProduct.map (AlgHom.id A _)
        (twistCoordinateAction _ (twistInvolutionIntegralLift D L t m) τ)
        (twistLeftCoaction ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier τ
          (s : TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier)) =
      twistLeftCoaction ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier τ
        (s : TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) :=
  twistLeftCoaction_descended _ (twistInvolutionIntegralLift D L t m) τ s

end Source

end LocalDensityMass.BasedLattice
