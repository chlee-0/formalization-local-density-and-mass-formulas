import LocalDensityMass.Geometry.Components.OddComponents.TwistIdentityQuotientScalar
import LocalDensityMass.Geometry.Components.OddComponents.TwistResidueTrivialization
import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedIdentitySelector

/-! The restricted quadratic splitting through the two complement ideals. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

section ComplementIdeals

variable {k B P O : Type*} [CommRing k] [CommRing B] [CommRing P] [CommRing O]
  [Algebra k B] [Algebra k P] [Algebra k O]

set_option maxHeartbeats 400000 in
/-- A trivialization carrying the selector to the identity selector
restricts through both whole complement quotients. -/
private def restrictQuadraticTrivialization
    (p : P) (e : O) (j : P →ₐ[k] B ⊗[k] O)
    (w : B ⊗[k] P ≃ₐ[k] B ⊗[k] O)
    (hw : ∀ b x, w (b ⊗ₜ[k] x) = (b ⊗ₜ[k] (1 : O)) * j x)
    (hp : j p = (1 : B) ⊗ₜ[k] e) :
    {v : (B ⊗[k] (P ⧸ Ideal.span {1 - p})) ≃ₐ[k] (B ⊗[k] (O ⧸ Ideal.span {1 - e})) //
      ∀ b x, v (b ⊗ₜ[k] Ideal.Quotient.mk _ x) =
        (b ⊗ₜ[k] (1 : O ⧸ Ideal.span {1 - e})) *
          Algebra.TensorProduct.map (AlgHom.id k B) (Ideal.Quotient.mkₐ k (Ideal.span {1 - e})) (j x)} := by
  let I := Ideal.span ({1 - (1 : B) ⊗ₜ[k] p} : Set (B ⊗[k] P))
  let J := Ideal.span ({1 - (1 : B) ⊗ₜ[k] e} : Set (B ⊗[k] O))
  have hi : J = I.map w.toRingHom := by
    dsimp only [I, J]
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {1 - (1 : B) ⊗ₜ[k] e} = Ideal.span {w (1 - (1 : B) ⊗ₜ[k] p)}
    rw [map_sub, map_one, hw, hp, ← Algebra.TensorProduct.one_def, one_mul]
  let a := identityComplementTensorEquiv (k := k) (B := B) p
  let b := identityComplementTensorEquiv (k := k) (B := B) e
  let f := Ideal.quotientEquivAlg I J w hi
  refine ⟨a.trans (f.trans b.symm), ?_⟩
  intro c x
  let q := Algebra.TensorProduct.map (AlgHom.id k B) (Ideal.Quotient.mkₐ k (Ideal.span {1 - e}))
  apply b.injective
  have ha :
      a (c ⊗ₜ[k] Ideal.Quotient.mk _ x) = Ideal.Quotient.mk I (c ⊗ₜ[k] x) := by
    exact AlgHom.congr_fun (identityComplementTensorEquiv_comp (k := k) (B := B) p) (c ⊗ₜ[k] x)
  have hb (z : B ⊗[k] O) : b (q z) = Ideal.Quotient.mk J z :=
    AlgHom.congr_fun (identityComplementTensorEquiv_comp (k := k) (B := B) e) z
  change b (b.symm (f (a (c ⊗ₜ[k] Ideal.Quotient.mk _ x)))) =
    b ((c ⊗ₜ[k] (1 : O ⧸ Ideal.span {1 - e})) * q (j x))
  rw [b.apply_symm_apply, ha]
  change Ideal.Quotient.mk J (w (c ⊗ₜ[k] x)) = _
  rw [hw]
  have hq : q ((c ⊗ₜ[k] (1 : O)) * j x) =
      (c ⊗ₜ[k] (1 : O ⧸ Ideal.span {1 - e})) * q (j x) := by
    simp only [q, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  rw [← hq, hb]

end ComplementIdeals

universe u

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance restrictedTrivializationResidueRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance restrictedTrivializationResidueAlgebra : Algebra κ O :=
  (M).componentResidueRingAlgebra D m

set_option maxHeartbeats 600000 in
private def twistRestrictedQuadraticTrivializationBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let f := @twistDescendedResidueRingEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let e := (M).identityResidueIdempotent D m
  let p := @twistDescendedIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let c := @twistFixedResidueIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let w := @twistResidueTrivialization A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let h := @twistResidueTrivializationTmul A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let j := (AlgHom.equalizer (twistResidueCoordinateAction D L t m τ)
    (AlgHom.id κ (Bκ ⊗[κ] O))).val.comp f.toAlgHom
  fun hm hR =>
    let hp : j (p hm hR) = (1 : Bκ) ⊗ₜ[κ] e :=
      congrArg Subtype.val (f.apply_symm_apply (c hm hR))
    restrictQuadraticTrivialization (p hm hR) e j w h hp

/-- Restrict the reduced integral splitting through the complement ideals. -/
def twistRestrictedQuadraticTrivialization :=
  let binding := @twistRestrictedQuadraticTrivializationBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).val

/-- The restricted splitting uses the identity quotient on each representative. -/
def twistRestrictedQuadraticTrivializationTmul :=
  let binding := @twistRestrictedQuadraticTrivializationBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).property

end LocalDensityMass.BasedLattice
