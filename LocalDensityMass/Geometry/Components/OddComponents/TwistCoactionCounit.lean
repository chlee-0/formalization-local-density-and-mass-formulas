import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedCoaction

/-! The counit law for the left coaction on the coordinate ring of the twist
P = Spec (latticeTwistDescendedRing D L t m τ) in `lem:auxiliary-plane-twist`.

* For every affine A-group O with comultiplication Δ and counit ε,
 (ε ⊗ id) ∘ Δ = id, written as `lift (ofId ∘ ε) id ∘ Δ = id` (`comultiplication_counit_left`);
 on points it is 1 · 𝟙 = 𝟙.
* The base-changed left coaction c : B ⊗[A] O → O ⊗[A] (B ⊗[A] O) satisfies the same counit law
 (`twistCounitMap_comp_coaction`).
* For flat O, the descended coaction S → O ⊗[A] S satisfies the counit law on S
 (`descendedCounitMap_comp_coaction`), because S → B ⊗[A] O is injective and the counit maps are
 compatible with the inclusions (`val_comp_descendedCounitMap`).
Source instance: at a terminal stage hm, for the same integral-model stage and the same integral
lift R (`twistDescendedCoaction_counit`). -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

section Counit
variable {A : Type u} [CommRing A] (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)]

/-- The left counit map O ⊗[A] O → O, a ⊗ f ↦ ε(a) f. -/
def counitLeftMap : O ⊗[A] O →ₐ[A] O :=
  Algebra.TensorProduct.lift ((Algebra.ofId A O).comp (counit (A := A) O)) (AlgHom.id A O)
    (fun _ _ => Commute.all _ _)

/-- **Counit law.** (ε ⊗ id) ∘ Δ = id, from 1 · 𝟙 = 𝟙 on points. -/
theorem comultiplication_counit_left :
    (counitLeftMap O).comp (comultiplication (A := A) O) = AlgHom.id A O := by
  have h1 : affineMap (counitLeftMap O) ≫
      affineMap (Algebra.TensorProduct.includeLeft : O →ₐ[A] O ⊗[A] O) = 1 := by
    rw [← affineMap_comp, counitLeftMap, Algebra.TensorProduct.lift_comp_includeLeft,
      ← coordinates_one, affineMap_coordinates]
  have h2 : affineMap (counitLeftMap O) ≫
      affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] O ⊗[A] O) =
        affineMap (AlgHom.id A O) := by
    rw [← affineMap_comp, counitLeftMap, Algebra.TensorProduct.lift_comp_includeRight']
  calc (counitLeftMap O).comp (comultiplication (A := A) O)
      = coordinates O (affineMap (counitLeftMap O) ≫
          (affineMap (Algebra.TensorProduct.includeLeft : O →ₐ[A] O ⊗[A] O) *
            affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] O ⊗[A] O))) :=
        (coordinates_comp O _ _).symm
    _ = coordinates O (1 * affineMap (AlgHom.id A O)) := by rw [MonObj.comp_mul, h1, h2]
    _ = AlgHom.id A O := by rw [one_mul, coordinates_affineMap]

end Counit

section Twist
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)

/-- The counit map O ⊗[A] (B ⊗[A] O) → B ⊗[A] O, a ⊗ x ↦ ε(a) x. -/
def twistCounitMap : O ⊗[A] (TwistRing τ ⊗[A] O) →ₐ[A] TwistRing τ ⊗[A] O :=
  Algebra.TensorProduct.lift ((Algebra.ofId A (TwistRing τ ⊗[A] O)).comp (counit (A := A) O))
    (AlgHom.id A _) (fun _ _ => Commute.all _ _)

/-- The counit map is compatible with B ⊗ - applied to the left counit map of O. -/
theorem twistCounitMap_comp_mapIncludeRight :
    (twistCounitMap O τ).comp (Algebra.TensorProduct.map (AlgHom.id A O)
        (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)) =
      (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O).comp
        (counitLeftMap O) := by
  apply Algebra.TensorProduct.ext'
  intro a g
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.includeRight_apply, twistCounitMap, counitLeftMap,
    Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    smul_mul_assoc, one_mul, one_mul, TensorProduct.tmul_smul]

/-- **Counit law for the base-changed coaction.** (ε ⊗ id) ∘ c = id on B ⊗[A] O. -/
theorem twistCounitMap_comp_coaction :
    (twistCounitMap O τ).comp (twistLeftCoaction O τ) = AlgHom.id A _ := by
  have hR : (twistCounitMap O τ).comp (twistLeftCoactionRight O τ) =
      Algebra.TensorProduct.includeRight := by
    rw [twistLeftCoactionRight, ← AlgHom.comp_assoc, twistCounitMap_comp_mapIncludeRight,
      AlgHom.comp_assoc, comultiplication_counit_left, AlgHom.comp_id]
  apply Algebra.TensorProduct.ext'
  intro b f
  have hf := congrArg (fun φ : O →ₐ[A] TwistRing τ ⊗[A] O => φ f) hR
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply] at hf
  rw [AlgHom.comp_apply, twistLeftCoaction_tmul, map_mul, hf, AlgHom.id_apply]
  simp only [twistCounitMap, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
    Function.comp_apply, map_one, AlgHom.id_apply, one_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one]

/-- The counit map O ⊗[A] S → S on the descended ring. -/
def descendedCounitMap : O ⊗[A] twistDescendedRing O r τ →ₐ[A] twistDescendedRing O r τ :=
  Algebra.TensorProduct.lift ((Algebra.ofId A (twistDescendedRing O r τ)).comp
    (counit (A := A) O)) (AlgHom.id A _) (fun _ _ => Commute.all _ _)

/-- The counit maps are compatible with the inclusions S → B ⊗[A] O. -/
theorem val_comp_descendedCounitMap :
    (twistDescendedRing O r τ).val.comp (descendedCounitMap O r τ) =
      (twistCounitMap O τ).comp (twistDescendedInclusion O r τ) := by
  apply Algebra.TensorProduct.ext'
  intro a s
  simp only [AlgHom.comp_apply, descendedCounitMap, twistCounitMap, twistDescendedInclusion,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_comp,
    Function.comp_apply, AlgHom.id_apply, map_mul, Algebra.ofId_apply, AlgHom.commutes]

/-- **Counit law on S.** For flat O, (ε ⊗ id_S) ∘ (descended coaction) = id_S. -/
theorem descendedCounitMap_comp_coaction [Module.Flat A O] :
    (descendedCounitMap O r τ).comp (twistDescendedCoaction O r τ) = AlgHom.id A _ := by
  apply AlgHom.ext
  intro s
  apply Subtype.val_injective
  have h1 := congrArg (fun φ : O ⊗[A] twistDescendedRing O r τ →ₐ[A] TwistRing τ ⊗[A] O =>
    φ (twistDescendedCoaction O r τ s)) (val_comp_descendedCounitMap O r τ)
  have h2 := congrArg (fun φ : TwistRing τ ⊗[A] O →ₐ[A] TwistRing τ ⊗[A] O =>
    φ (s : TwistRing τ ⊗[A] O)) (twistCounitMap_comp_coaction O τ)
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Subalgebra.coe_val] at h1 h2 ⊢
  rw [h1, twistDescendedInclusion_coaction, h2]

end Twist

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

/-- At a terminal stage hm, the descended left coaction on the same descended ring satisfies the
counit law. -/
theorem twistDescendedCoaction_counit
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
    (descendedCounitMap _ (twistInvolutionIntegralLift D L t m) τ).comp
        (twistDescendedCoaction _ (twistInvolutionIntegralLift D L t m) τ) = AlgHom.id A _ := by
  letI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
  exact descendedCounitMap_comp_coaction _ (twistInvolutionIntegralLift D L t m) τ

end Source

end LocalDensityMass.BasedLattice
