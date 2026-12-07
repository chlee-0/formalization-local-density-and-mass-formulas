import LocalDensityMass.Geometry.Components.OddComponents.TwistCoactionCounit
import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupCoalgebra

/-! Coassociativity of the left coaction on the coordinate ring of the twist
P = Spec (latticeTwistDescendedRing D L t m τ) in `lem:auxiliary-plane-twist`.

Let O be the coordinate ring of an affine A-group with comultiplication Δ, B = TwistRing τ,
c : B ⊗[A] O → O ⊗[A] (B ⊗[A] O) the base-changed left coaction and, for flat O,
φ : S → O ⊗[A] S the descended coaction on S = (B ⊗[A] O)^ι.
* The O-part of c is coassociative (`twistLeftCoactionRight_coassoc`), from the placed
 coassociativity of Δ (`AffineGroupCoalgebra.coassociativity`, read from the group law).
* c is coassociative: (Δ ⊗ id) ∘ c = assoc⁻¹ ∘ (id_O ⊗ c) ∘ c (`twistLeftCoaction_coassoc`).
* For flat O, φ is coassociative: (id_O ⊗ φ) ∘ φ = assoc ∘ (Δ ⊗ id_S) ∘ φ
 (`twistDescendedCoaction_coassoc`), because O ⊗[A] (O ⊗[A] S) → O ⊗[A] (O ⊗[A] (B ⊗[A] O)) is
 injective (`twistDescendedInclusionTwo_injective`).
Source instance: at a terminal stage hm, for the same integral-model stage and the same integral
lift R (`twistDescendedCoaction_dilatation_coassoc`). -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

section Twist
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)

/-- Δ ⊗ id commutes with id ⊗ includeRight on O ⊗[A] O. -/
theorem comultiplication_map_includeRight (z : O ⊗[A] O) :
    Algebra.TensorProduct.map (comultiplication (A := A) O) (AlgHom.id A (TwistRing τ ⊗[A] O))
        (Algebra.TensorProduct.map (AlgHom.id A O)
          (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O) z) =
      Algebra.TensorProduct.map (AlgHom.id A (O ⊗[A] O))
          (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)
        (Algebra.TensorProduct.map (comultiplication (A := A) O) (AlgHom.id A O) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The associator is natural in the third factor for id ⊗ includeRight. -/
theorem includeRight_assoc_symm (w : O ⊗[A] (O ⊗[A] O)) :
    Algebra.TensorProduct.map (AlgHom.id A (O ⊗[A] O))
        (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)
        ((Algebra.TensorProduct.assoc A A A O O O).symm w) =
      (Algebra.TensorProduct.assoc A A A O O (TwistRing τ ⊗[A] O)).symm
        (Algebra.TensorProduct.map (AlgHom.id A O) (Algebra.TensorProduct.map (AlgHom.id A O)
          (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul b d => rfl
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The O-part of the left coaction, rewritten through Δ. -/
theorem map_twistLeftCoactionRight (z : O ⊗[A] O) :
    Algebra.TensorProduct.map (AlgHom.id A O) (Algebra.TensorProduct.map (AlgHom.id A O)
        (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O))
        (Algebra.TensorProduct.map (AlgHom.id A O) (comultiplication (A := A) O) z) =
      Algebra.TensorProduct.map (AlgHom.id A O) (twistLeftCoactionRight O τ) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **Coassociativity of the O-part.** (Δ ⊗ id) ∘ c_O = assoc⁻¹ ∘ (id_O ⊗ c_O) ∘ Δ. -/
theorem twistLeftCoactionRight_coassoc :
    (Algebra.TensorProduct.map (comultiplication (A := A) O)
        (AlgHom.id A (TwistRing τ ⊗[A] O))).comp (twistLeftCoactionRight O τ) =
      (Algebra.TensorProduct.assoc A A A O O (TwistRing τ ⊗[A] O)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id A O) (twistLeftCoactionRight O τ)).comp
          (comultiplication (A := A) O)) := by
  apply AlgHom.ext
  intro f
  have hco := congrArg (fun φ : O →ₐ[A] (O ⊗[A] O) ⊗[A] O => φ f)
    (AffineGroupCoalgebra.coassociativity (k := A) O)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hco ⊢
  have hc : twistLeftCoactionRight O τ f = Algebra.TensorProduct.map (AlgHom.id A O)
      (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)
        (comultiplication (A := A) O f) := rfl
  rw [hc, comultiplication_map_includeRight, hco, includeRight_assoc_symm,
    map_twistLeftCoactionRight]

/-- **Coassociativity of the base-changed coaction.** (Δ ⊗ id) ∘ c = assoc⁻¹ ∘ (id_O ⊗ c) ∘ c. -/
theorem twistLeftCoaction_coassoc :
    (Algebra.TensorProduct.map (comultiplication (A := A) O)
        (AlgHom.id A (TwistRing τ ⊗[A] O))).comp (twistLeftCoaction O τ) =
      (Algebra.TensorProduct.assoc A A A O O (TwistRing τ ⊗[A] O)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id A O) (twistLeftCoaction O τ)).comp
          (twistLeftCoaction O τ)) := by
  have hR : (twistLeftCoaction O τ).comp Algebra.TensorProduct.includeRight =
      twistLeftCoactionRight O τ := by
    rw [twistLeftCoaction, Algebra.TensorProduct.lift_comp_includeRight']
  have hC : (Algebra.TensorProduct.map (AlgHom.id A O) (twistLeftCoaction O τ)).comp
      (twistLeftCoactionRight O τ) =
      (Algebra.TensorProduct.map (AlgHom.id A O) (twistLeftCoactionRight O τ)).comp
        (comultiplication (A := A) O) := by
    rw [twistLeftCoactionRight, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_id_comp, hR,
      twistLeftCoactionRight]
  apply Algebra.TensorProduct.ext'
  intro b f
  have h1 := congrArg (fun φ : O →ₐ[A] (O ⊗[A] O) ⊗[A] (TwistRing τ ⊗[A] O) => φ f)
    (twistLeftCoactionRight_coassoc O τ)
  have h2 := congrArg (fun φ : O →ₐ[A] O ⊗[A] (O ⊗[A] (TwistRing τ ⊗[A] O)) => φ f) hC
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h1 h2 ⊢
  rw [twistLeftCoaction_tmul, map_mul, map_mul, map_mul, h2, h1]
  congr 1
  simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, twistLeftCoaction_tmul,
    mul_one, Algebra.TensorProduct.assoc_symm_tmul]
  rw [Algebra.TensorProduct.one_def]

/-- The inclusion O ⊗[A] (O ⊗[A] S) → O ⊗[A] (O ⊗[A] (B ⊗[A] O)). -/
def twistDescendedInclusionTwo :
    O ⊗[A] (O ⊗[A] twistDescendedRing O r τ) →ₐ[A] O ⊗[A] (O ⊗[A] (TwistRing τ ⊗[A] O)) :=
  Algebra.TensorProduct.map (AlgHom.id A O) (twistDescendedInclusion O r τ)

/-- For flat O, the double inclusion is injective. -/
theorem twistDescendedInclusionTwo_injective [Module.Flat A O] :
    Function.Injective (twistDescendedInclusionTwo O r τ) := by
  intro x y hxy
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := O)
    (twistDescendedInclusion O r τ).toLinearMap (twistDescendedInclusion_injective O r τ)
  rw [← tensorMapId_apply_eq_lTensor, ← tensorMapId_apply_eq_lTensor]
  exact hxy

/-- The double inclusion intertwines id_O ⊗ φ with id_O ⊗ c. -/
theorem twistDescendedInclusionTwo_map_coaction [Module.Flat A O]
    (z : O ⊗[A] twistDescendedRing O r τ) :
    twistDescendedInclusionTwo O r τ
        (Algebra.TensorProduct.map (AlgHom.id A O) (twistDescendedCoaction O r τ) z) =
      Algebra.TensorProduct.map (AlgHom.id A O) (twistLeftCoaction O τ)
        (twistDescendedInclusion O r τ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a s =>
    rw [twistDescendedInclusionTwo, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, twistDescendedInclusion_coaction, twistDescendedInclusion,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    all_goals rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The double inclusion intertwines the associators. -/
theorem twistDescendedInclusionTwo_assoc
    (w : (O ⊗[A] O) ⊗[A] twistDescendedRing O r τ) :
    twistDescendedInclusionTwo O r τ
        (Algebra.TensorProduct.assoc A A A O O (twistDescendedRing O r τ) w) =
      Algebra.TensorProduct.assoc A A A O O (TwistRing τ ⊗[A] O)
        (Algebra.TensorProduct.map (AlgHom.id A (O ⊗[A] O)) (twistDescendedRing O r τ).val w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul y s =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | tmul a b => rfl
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Δ ⊗ id commutes with the inclusion S → B ⊗[A] O. -/
theorem val_map_comultiplication (z : O ⊗[A] twistDescendedRing O r τ) :
    Algebra.TensorProduct.map (AlgHom.id A (O ⊗[A] O)) (twistDescendedRing O r τ).val
        (Algebra.TensorProduct.map (comultiplication (A := A) O)
          (AlgHom.id A (twistDescendedRing O r τ)) z) =
      Algebra.TensorProduct.map (comultiplication (A := A) O) (AlgHom.id A (TwistRing τ ⊗[A] O))
        (twistDescendedInclusion O r τ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a s => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **Coassociativity on S.** For flat O, (id_O ⊗ φ) ∘ φ = assoc ∘ (Δ ⊗ id_S) ∘ φ. -/
theorem twistDescendedCoaction_coassoc [Module.Flat A O] :
    (Algebra.TensorProduct.map (AlgHom.id A O) (twistDescendedCoaction O r τ)).comp
        (twistDescendedCoaction O r τ) =
      (Algebra.TensorProduct.assoc A A A O O (twistDescendedRing O r τ)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comultiplication (A := A) O)
          (AlgHom.id A (twistDescendedRing O r τ))).comp (twistDescendedCoaction O r τ)) := by
  apply AlgHom.ext
  intro s
  apply twistDescendedInclusionTwo_injective O r τ
  have hB := congrArg (fun φ : TwistRing τ ⊗[A] O →ₐ[A] (O ⊗[A] O) ⊗[A] (TwistRing τ ⊗[A] O) =>
    φ (s : TwistRing τ ⊗[A] O)) (twistLeftCoaction_coassoc O τ)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hB ⊢
  rw [twistDescendedInclusionTwo_map_coaction, twistDescendedInclusion_coaction,
    twistDescendedInclusionTwo_assoc, val_map_comultiplication, twistDescendedInclusion_coaction,
    hB, AlgEquiv.apply_symm_apply]

end Twist

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

/-- At a terminal stage hm, the descended left coaction on the same descended ring is
coassociative. -/
theorem twistDescendedCoaction_dilatation_coassoc
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
    (Algebra.TensorProduct.map (AlgHom.id A _)
        (twistDescendedCoaction _ (twistInvolutionIntegralLift D L t m) τ)).comp
        (twistDescendedCoaction _ (twistInvolutionIntegralLift D L t m) τ) =
      (Algebra.TensorProduct.assoc A A A ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
          ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
          (latticeTwistDescendedRing D L t m τ)).toAlgHom.comp
        ((Algebra.TensorProduct.map
          (comultiplication (A := A) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier)
          (AlgHom.id A (latticeTwistDescendedRing D L t m τ))).comp
          (twistDescendedCoaction _ (twistInvolutionIntegralLift D L t m) τ)) := by
  letI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
  exact twistDescendedCoaction_coassoc _ (twistInvolutionIntegralLift D L t m) τ

end Source

end LocalDensityMass.BasedLattice
