import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedIdentityQuotient
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedFixedLeftCoaction

/-! Transport the restricted coaction to the quotient of Pκ. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

private def transportRestrictedLeftCoaction
    {k H C P : Type u} [CommRing k] [CommRing H] [CommRing C] [CommRing P]
    [Algebra k H] [Algebra k C] [Algebra k P]
    (g : C →ₐ[k] C) (c : C →ₐ[k] H ⊗[k] C)
    (j : P ≃ₐ[k] twistFixed g) (d : twistFixed g →ₐ[k] H ⊗[k] twistFixed g)
    (h : (Algebra.TensorProduct.map (AlgHom.id k H) (twistFixed g).val).comp d =
      c.comp (twistFixed g).val) :
    {δ : P →ₐ[k] H ⊗[k] P //
      (Algebra.TensorProduct.map (AlgHom.id k H) ((twistFixed g).val.comp j.toAlgHom)).comp δ =
        c.comp ((twistFixed g).val.comp j.toAlgHom)} := by
  let i := AlgHom.id k H
  let forward := Algebra.TensorProduct.map i j.toAlgHom
  let backward := Algebra.TensorProduct.map i j.symm.toAlgHom
  let inclusion := Algebra.TensorProduct.map i (twistFixed g).val
  have hinv : forward.comp backward = AlgHom.id k (H ⊗[k] twistFixed g) := by
    dsimp only [forward, backward, i]
    rw [← Algebra.TensorProduct.map_id_comp, AlgEquiv.comp_symm, Algebra.TensorProduct.map_id]
  refine ⟨backward.comp (d.comp j.toAlgHom), ?_⟩
  calc
    _ = (inclusion.comp forward).comp (backward.comp (d.comp j.toAlgHom)) := by
      rw [Algebra.TensorProduct.map_id_comp] <;> rfl
    _ = inclusion.comp (d.comp j.toAlgHom) := by
      rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc forward backward, hinv, AlgHom.id_comp]
    _ = _ := by rw [← AlgHom.comp_assoc, h, AlgHom.comp_assoc]

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance quotientLeftCoactionIdentityRing : CommRing Q := inferInstance
local instance quotientLeftCoactionIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 600000 in
private def twistDescendedQuotientLeftCoactionBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  let j := @twistDescendedIdentityQuotientEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let d := @twistRestrictedFixedLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let square := @twistRestrictedFixedLeftCoactionCompInclusion A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => transportRestrictedLeftCoaction _ _ (j hm hR) (d hm hR) (square hm hR)

/-- The coaction on the complement quotient of the descended special fibre. -/
def twistDescendedQuotientLeftCoaction :=
  let binding := @twistDescendedQuotientLeftCoactionBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).val

/-- The coaction on the quotient recovers left multiplication in the
quadratic residue coordinates under their quotient comparison. -/
def twistDescendedQuotientLeftCoactionCompInclusion :=
  let binding := @twistDescendedQuotientLeftCoactionBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).property

end LocalDensityMass.BasedLattice
