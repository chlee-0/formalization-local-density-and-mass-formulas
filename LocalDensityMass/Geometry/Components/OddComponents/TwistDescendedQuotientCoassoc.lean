import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedQuotientLeftCoaction
import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupCoalgebra
import Mathlib.RingTheory.Flat.Equalizer

/-! Coassociativity on the complement quotient. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

universe u

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

section ScalarCoaction

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
  (H : Type u) [CommRing H] [Algebra k H] [GrpObj (affine (A := k) H)]

private def scalarLeftCoactionRight : H →ₐ[k] H ⊗[k] (B ⊗[k] H) :=
  (Algebra.TensorProduct.map (R := k) (AlgHom.id k H)
    (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)).comp
      (comultiplication (A := k) H)

/-- Δ ⊗ id commutes with id ⊗ includeRight on H ⊗[k] H. -/
private theorem scalarComultiplication_map_includeRight (z : H ⊗[k] H) :
    Algebra.TensorProduct.map (R := k) (comultiplication (A := k) H) (AlgHom.id k (B ⊗[k] H))
        (Algebra.TensorProduct.map (R := k) (AlgHom.id k H)
          (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H) z) =
      Algebra.TensorProduct.map (R := k) (AlgHom.id k (H ⊗[k] H))
          (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)
        (Algebra.TensorProduct.map (R := k) (comultiplication (A := k) H) (AlgHom.id k H) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The associator is natural in the third factor for id ⊗ includeRight. -/
private theorem scalarIncludeRight_assoc_symm (w : H ⊗[k] (H ⊗[k] H)) :
    Algebra.TensorProduct.map (R := k) (AlgHom.id k (H ⊗[k] H))
        (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)
        ((Algebra.TensorProduct.assoc k k k H H H).symm w) =
      (Algebra.TensorProduct.assoc k k k H H (B ⊗[k] H)).symm
        (Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (Algebra.TensorProduct.map (R := k) (AlgHom.id k H)
          (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul b d => rfl
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The H-part of the left coaction, rewritten through Δ. -/
private theorem map_scalarLeftCoactionRight (z : H ⊗[k] H) :
    Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (Algebra.TensorProduct.map (R := k) (AlgHom.id k H)
        (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H))
        (Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (comultiplication (A := k) H) z) =
      Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (scalarLeftCoactionRight (k := k) (B := B) H) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **Coassociativity of the H-part.** (Δ ⊗ id) ∘ c_H = assoc⁻¹ ∘ (id_H ⊗ c_H) ∘ Δ. -/
private theorem scalarLeftCoactionRight_coassoc :
    (Algebra.TensorProduct.map (R := k) (comultiplication (A := k) H)
        (AlgHom.id k (B ⊗[k] H))).comp (scalarLeftCoactionRight (k := k) (B := B) H) =
      (Algebra.TensorProduct.assoc k k k H H (B ⊗[k] H)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (scalarLeftCoactionRight (k := k) (B := B) H)).comp
          (comultiplication (A := k) H)) := by
  apply AlgHom.ext
  intro f
  have hco := congrArg (fun φ : H →ₐ[k] (H ⊗[k] H) ⊗[k] H => φ f)
    (AffineGroupCoalgebra.coassociativity (k := k) H)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hco ⊢
  have hc : scalarLeftCoactionRight (k := k) (B := B) H f = Algebra.TensorProduct.map (R := k) (AlgHom.id k H)
      (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)
        (comultiplication (A := k) H f) := rfl
  rw [hc, scalarComultiplication_map_includeRight, hco, scalarIncludeRight_assoc_symm,
    map_scalarLeftCoactionRight]

/-- **Coassociativity of the base-changed coaction.** (Δ ⊗ id) ∘ c = assoc⁻¹ ∘ (id_H ⊗ c) ∘ c. -/
private theorem scalarLeftCoaction_coassoc :
    (Algebra.TensorProduct.map (R := k) (comultiplication (A := k) H)
        (AlgHom.id k (B ⊗[k] H))).comp (scalarLeftCoaction (B := B) (comultiplication (A := k) H)) =
      (Algebra.TensorProduct.assoc k k k H H (B ⊗[k] H)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (scalarLeftCoaction (B := B) (comultiplication (A := k) H))).comp
          (scalarLeftCoaction (B := B) (comultiplication (A := k) H))) := by
  have hR : (scalarLeftCoaction (B := B) (comultiplication (A := k) H)).comp Algebra.TensorProduct.includeRight =
      scalarLeftCoactionRight (k := k) (B := B) H := by
    rw [scalarLeftCoaction, Algebra.TensorProduct.lift_comp_includeRight'] <;> rfl
  have hC : (Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (scalarLeftCoaction (B := B) (comultiplication (A := k) H))).comp
      (scalarLeftCoactionRight (k := k) (B := B) H) =
      (Algebra.TensorProduct.map (R := k) (AlgHom.id k H) (scalarLeftCoactionRight (k := k) (B := B) H)).comp
        (comultiplication (A := k) H) := by
    rw [scalarLeftCoactionRight, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_id_comp, hR,
      scalarLeftCoactionRight]
  apply Algebra.TensorProduct.ext'
  intro b f
  have h1 := congrArg (fun φ : H →ₐ[k] (H ⊗[k] H) ⊗[k] (B ⊗[k] H) => φ f)
    (scalarLeftCoactionRight_coassoc (k := k) (B := B) H)
  have h2 := congrArg (fun φ : H →ₐ[k] H ⊗[k] (H ⊗[k] (B ⊗[k] H)) => φ f) hC
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h1 h2 ⊢
  have htmul (b : B) (x : H) :
      scalarLeftCoaction (B := B) (comultiplication (A := k) H) (b ⊗ₜ[k] x) =
        ((1 : H) ⊗ₜ[k] (b ⊗ₜ[k] (1 : H))) * scalarLeftCoactionRight (k := k) (B := B) H x :=
    scalarLeftCoaction_tmul _ _ _
  rw [htmul, map_mul, map_mul, map_mul, h2, h1]
  congr 1
  simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, scalarLeftCoaction_tmul,
    mul_one, Algebra.TensorProduct.assoc_symm_tmul]
  rw [Algebra.TensorProduct.one_def]


end ScalarCoaction

section QuotientCoaction

variable {k H T U : Type u} [Field k] [CommRing H] [CommRing T] [CommRing U]
  [Algebra k H] [Algebra k T] [Algebra k U]

private theorem tensorLeftMap_injective (u : T →ₐ[k] U) (hu : Function.Injective u) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k H) u) := by
  intro x y h
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := H) u.toLinearMap hu
  exact h

private theorem associator_natural_third (u : T →ₐ[k] U) (z : (H ⊗[k] H) ⊗[k] T) :
    Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.map (AlgHom.id k H) u)
        (Algebra.TensorProduct.assoc k k k H H T z) =
      Algebra.TensorProduct.assoc k k k H H U
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) u z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y t =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul a b => rfl

private theorem coassociativity_of_inclusion
    (Δ : H →ₐ[k] H ⊗[k] H) (u : T →ₐ[k] U) (hu : Function.Injective u)
    (d : T →ₐ[k] H ⊗[k] T) (c : U →ₐ[k] H ⊗[k] U)
    (square : (Algebra.TensorProduct.map (AlgHom.id k H) u).comp d = c.comp u)
    (hc : (Algebra.TensorProduct.map Δ (AlgHom.id k U)).comp c =
      (Algebra.TensorProduct.assoc k k k H H U).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k H) c).comp c)) :
    (Algebra.TensorProduct.map (AlgHom.id k H) d).comp d =
      (Algebra.TensorProduct.assoc k k k H H T).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id k T)).comp d) := by
  let I := Algebra.TensorProduct.map (AlgHom.id k H) u
  let I₂ := Algebra.TensorProduct.map (AlgHom.id k H) I
  have inj : Function.Injective I₂ :=
    tensorLeftMap_injective I (tensorLeftMap_injective u hu)
  have hi (x : T) : I (d x) = c (u x) := AlgHom.congr_fun square x
  have inner (z : H ⊗[k] T) :
      I₂ (Algebra.TensorProduct.map (AlgHom.id k H) d z) =
        Algebra.TensorProduct.map (AlgHom.id k H) c (I z) := by
    have h : I₂.comp (Algebra.TensorProduct.map (AlgHom.id k H) d) =
        (Algebra.TensorProduct.map (AlgHom.id k H) c).comp I := by
      dsimp only [I₂, I]
      rw [← Algebra.TensorProduct.map_id_comp, ← Algebra.TensorProduct.map_id_comp, square]
    exact AlgHom.congr_fun h z
  have outer (z : H ⊗[k] T) :
      Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) u
          (Algebra.TensorProduct.map Δ (AlgHom.id k T) z) =
        Algebra.TensorProduct.map Δ (AlgHom.id k U) (I z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  apply AlgHom.ext
  intro x
  apply inj
  have hBase := AlgHom.congr_fun hc (u x)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hBase ⊢
  rw [inner, hi, show I₂ _ = _ from associator_natural_third u _, outer, hi,
    hBase, AlgEquiv.apply_symm_apply]

end QuotientCoaction

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance quotientCoassocIdentityRing : CommRing Q := inferInstance
local instance quotientCoassocIdentityAlgebra : Algebra κ Q := inferInstance
local instance quotientCoassocIdentityGroup :
    GrpObj (AffineEtaleReduction.affine (A := κ) Q) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m

set_option maxHeartbeats 600000 in
/-- The quotient coaction is coassociative for the identity group. -/
def twistDescendedQuotientLeftCoactionCoassoc :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  let j := @twistDescendedIdentityQuotientEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let d := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let square := @twistDescendedQuotientLeftCoactionCompInclusion A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let Δ := AffineEtaleReduction.comultiplication (A := κ) Q
  let hc := scalarLeftCoaction_coassoc (B := Bκ) Q
  fun hm hR =>
    let E := j hm hR
    coassociativity_of_inclusion Δ _ (Subtype.val_injective.comp E.injective)
      (d hm hR) _ (square hm hR) hc

end LocalDensityMass.BasedLattice
