import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedResidueRing

/-! Reduction of the integral trivialization and its coordinate formula. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

universe u

section ScalarComparison

variable {A K B S R : Type u} [CommRing A] [CommRing K] [CommRing B]
  [CommRing S] [CommRing R] [Algebra A K] [Algebra A B] [Algebra A S] [Algebra A R]

local instance residueTrivializationRightAlgebra :
    Algebra K (B ⊗[A] K) := Algebra.TensorProduct.rightAlgebra

private def residueTrivializationReassociate :
    (K ⊗[A] (B ⊗[A] S)) ≃ₐ[K] ((B ⊗[A] K) ⊗[K] (K ⊗[A] S)) :=
  (Algebra.TensorProduct.assoc A A K K B S).symm.trans
    ((Algebra.TensorProduct.congr (Algebra.TensorProduct.commRight A K B)
      (AlgEquiv.refl : S ≃ₐ[A] S)).trans
      (Algebra.TensorProduct.cancelBaseChange A K K (B ⊗[A] K) S).symm)

private theorem residueTrivializationReassociate_tmul (a : K) (b : B) (s : S) :
    residueTrivializationReassociate (a ⊗ₜ[A] (b ⊗ₜ[A] s)) =
      (b ⊗ₜ[A] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] s) := by
  simp only [residueTrivializationReassociate, AlgEquiv.trans_apply,
    Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  rfl

private def reduceTrivialization
    (i : S →ₐ[A] B ⊗[A] R) (E : B ⊗[A] S ≃ₐ[A] B ⊗[A] R)
    (hE : ∀ b s, E (b ⊗ₜ[A] s) = (b ⊗ₜ[A] (1 : R)) * i s)
    (r : K ⊗[A] (B ⊗[A] R) ≃ₐ[K] (B ⊗[A] K) ⊗[K] (K ⊗[A] R))
    (hr : ∀ a b x, r (a ⊗ₜ[A] (b ⊗ₜ[A] x)) =
      (b ⊗ₜ[A] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] x))
    (j : K ⊗[A] S →ₐ[K] (B ⊗[A] K) ⊗[K] (K ⊗[A] R))
    (hj : j = r.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K K) i)) :
    {e : ((B ⊗[A] K) ⊗[K] (K ⊗[A] S)) ≃ₐ[K] ((B ⊗[A] K) ⊗[K] (K ⊗[A] R)) //
      ∀ b x, e (b ⊗ₜ[K] x) = (b ⊗ₜ[K] (1 : K ⊗[A] R)) * j x} := by
  let T := residueTrivializationReassociate (A := A) (K := K) (B := B) (S := S)
  let Eκ := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) E
  let left : B ⊗[A] K →ₐ[K] (B ⊗[A] K) ⊗[K] (K ⊗[A] R) :=
    Algebra.TensorProduct.includeLeft
  let comparison := Algebra.TensorProduct.lift left j (fun _ _ => Commute.all _ _)
  have h : comparison.comp T.toAlgHom = r.toAlgHom.comp Eκ.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a y
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b s =>
        change comparison (T (a ⊗ₜ[A] (b ⊗ₜ[A] s))) = r (a ⊗ₜ[A] E (b ⊗ₜ[A] s))
        rw [residueTrivializationReassociate_tmul, hE]
        have hsplit :
            (a ⊗ₜ[A] (b ⊗ₜ[A] (1 : R))) * ((1 : K) ⊗ₜ[A] i s) =
              a ⊗ₜ[A] ((b ⊗ₜ[A] (1 : R)) * i s) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [← hsplit, map_mul, hr]
        have hs : j ((1 : K) ⊗ₜ[A] s) = r ((1 : K) ⊗ₜ[A] i s) := by
          rw [hj] <;> rfl
        rw [← hs]
        exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  refine ⟨T.symm.trans (Eκ.trans r), ?_⟩
  intro b x
  have hp := (AlgHom.congr_fun h (T.symm (b ⊗ₜ[K] x))).symm
  change r (Eκ (T.symm (b ⊗ₜ[K] x))) = comparison (T (T.symm (b ⊗ₜ[K] x))) at hp
  rw [T.apply_symm_apply] at hp
  exact hp.trans (Algebra.TensorProduct.lift_tmul _ _ _ _ _)

end ScalarComparison

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "R" => AffineEtaleReduction.GroupAlgebra.carrier (geometricDilatationStage (multiHyperbolicSum D L t) D m)
local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance residueTrivializationRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance residueTrivializationAlgebra : Algebra κ O :=
  (M).componentResidueRingAlgebra D m

set_option maxHeartbeats 600000 in
private def twistResidueTrivializationBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let S := latticeTwistDescendedRing D L t m τ
  let r := twistInvolutionIntegralLift D L t m
  let E := (latticeTwistDescendedBaseChangeEquiv D L t m τ).restrictScalars A
  let scalar := twistCoordinateScalarEquiv D L t m τ
  let fixed := @twistDescendedResidueRingEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let j := (AlgHom.equalizer (twistResidueCoordinateAction D L t m τ)
    (AlgHom.id κ (Bκ ⊗[κ] O))).val.comp fixed.toAlgHom
  have hE (b : TwistRing τ) (s : S) :
      E (b ⊗ₜ[A] s) = (b ⊗ₜ[A] (1 : R)) * S.val s :=
    twistDescendedBaseChangeMap_tmul R r τ b s
  have hj : j = scalar.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id κ κ) S.val) := by
    ext x
    rfl
  reduceTrivialization S.val E hE scalar (twistCoordinateScalarEquiv_tmul D L t m τ) j hj

/-- The integral trivialization reduced to the quadratic residue algebra. -/
def twistResidueTrivialization :=
  (twistResidueTrivializationBinding D L t m τ).val

/-- On all tensors, the reduced trivialization uses the placed fixed inclusion. -/
def twistResidueTrivializationTmul :=
  (twistResidueTrivializationBinding D L t m τ).property

end LocalDensityMass.BasedLattice
