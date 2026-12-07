import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedIdentitySelector
import LocalDensityMass.Geometry.Components.OddComponents.TwistFixedIdempotentQuotient
import LocalDensityMass.Geometry.Components.OddComponents.TwistIdentityQuotientScalar
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedCoordinateAction

/-! Identify the fixed coordinates of the restricted twist with the
quotient of the descended special fibre by the identity complement. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

private def transportFixedIdempotentQuotient
    {k P R S : Type*} [CommRing k] [CommRing P] [CommRing R] [CommRing S]
    [Algebra k P] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] R) (g : S →ₐ[k] S) (q : R →ₐ[k] S) (hcomm : g.comp q = q.comp f)
    (j : P ≃ₐ[k] twistFixed f) (c : twistFixed f) (p : P) (hp : j p = c)
    (hc : IsIdempotentElem c)
    (hker : RingHom.ker q.toRingHom = Ideal.span {1 - (c : R)})
    (hq : Function.Surjective q) :
    {E : (P ⧸ Ideal.span {1 - p}) ≃ₐ[k] twistFixed g //
      ∀ x : P, ((E (Ideal.Quotient.mk _ x)) : S) = q ((j x : twistFixed f) : R)} := by
  have hI : Ideal.span {1 - c} = (Ideal.span {1 - p}).map j.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {1 - c} = Ideal.span {j (1 - p)}
    rw [map_sub, map_one, hp]
  let J := Ideal.quotientEquivAlg _ _ j hI
  have he : IsIdempotentElem (c : R) := hc.map (twistFixed f).val
  have hf : f (c : R) = (c : R) := (AlgHom.mem_equalizer f (AlgHom.id k R) _).mp c.property
  let E := twistFixedIdempotentQuotientEquiv f g q hcomm (c : R) he hf hker hq
  refine ⟨J.trans E, ?_⟩
  intro x
  change (E (J (Ideal.Quotient.mk _ x)) : S) = _
  rw [show J (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (j x) from rfl]
  exact twistFixedIdempotentQuotientEquiv_mk f g q hcomm (c : R) he hf hker hq (j x)

universe u
variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m
local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance quotientTransportRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance quotientTransportAlgebra : Algebra κ O := (M).componentResidueRingAlgebra D m
local instance quotientTransportIdentityRing : CommRing Q := inferInstance
local instance quotientTransportIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 600000 in
private def twistDescendedIdentityQuotientBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  let selector := @twistFixedResidueIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let idem := @twistFixedResidueIdentityIdempotentIdem A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let descended := @twistDescendedIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let j := @twistDescendedResidueRingEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let square := @twistRestrictedCoordinateActionComp A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  let e := (M).identityResidueIdempotent D m
  let ker := identityComplementTensorMap_ker (k := κ) (B := Bκ) e
  let surj := identityComplementTensorMap_surjective (k := κ) (B := Bκ) e
  fun hm hR =>
    transportFixedIdempotentQuotient _ _ _ (square hm hR τ) j
      (selector hm hR) (descended hm hR) (j.apply_symm_apply (selector hm hR))
      (idem hm hR) ker surj

/-- The fixed coordinates of the restricted action are the whole quotient of
O(Pκ) by the complement of its identity selector. -/
def twistDescendedIdentityQuotientEquiv :=
  let binding := @twistDescendedIdentityQuotientBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).val

/-- On every representative the quotient applies the tensor extension of the
identity quotient to the element's residue coordinate image. -/
def twistDescendedIdentityQuotientEquivMk :=
  let binding := @twistDescendedIdentityQuotientBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).property

end LocalDensityMass.BasedLattice
