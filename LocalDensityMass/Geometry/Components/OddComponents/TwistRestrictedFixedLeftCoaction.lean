import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedLeftCoactionEquivariance
import Mathlib.RingTheory.Flat.Equalizer

/-! The restricted left multiplication on the fixed algebra. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

section FixedCoaction

variable {k H C : Type u} [Field k] [CommRing H] [CommRing C]
  [Algebra k H] [Algebra k C] (g : C →ₐ[k] C)

private def fixedTensorInclusion : H ⊗[k] twistFixed g →ₐ[k] H ⊗[k] C :=
  Algebra.TensorProduct.map (AlgHom.id k H) (twistFixed g).val

private def fixedTensorEquiv :
    H ⊗[k] twistFixed g ≃ₗ[H]
      LinearMap.eqLocus (g.toLinearMap.baseChange H) (LinearMap.id.baseChange H) := by
  have h : (twistFixed g).toSubmodule = LinearMap.eqLocus g.toLinearMap LinearMap.id := by
    ext x
    rfl
  exact (LinearEquiv.baseChange k H _ _ (LinearEquiv.ofEq _ _ h)).trans
    (LinearMap.tensorEqLocusEquiv H H g.toLinearMap LinearMap.id)

private theorem fixedTensorEquiv_val (w : H ⊗[k] twistFixed g) :
    (fixedTensorEquiv g w).val = fixedTensorInclusion g w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.coe_zero]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul a x =>
      simp only [fixedTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        LinearEquiv.coe_ofEq_apply, LinearMap.tensorEqLocusEquiv_apply,
        fixedTensorInclusion, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl

private def restrictLeftCoaction (c : C →ₐ[k] H ⊗[k] C)
    (hcomm : c.comp g = (Algebra.TensorProduct.map (AlgHom.id k H) g).comp c) :
    {d : twistFixed g →ₐ[k] H ⊗[k] twistFixed g //
      (fixedTensorInclusion g).comp d = c.comp (twistFixed g).val} := by
  let I : H ⊗[k] twistFixed g →ₐ[k] H ⊗[k] C := fixedTensorInclusion g
  have hinj : Function.Injective I := by
    intro x y h
    apply (fixedTensorEquiv g).injective
    apply Subtype.ext
    simpa only [fixedTensorEquiv_val] using h
  have hrange (s : twistFixed g) : c (s : C) ∈ I.range := by
    have hs : g (s : C) = (s : C) := (AlgHom.mem_equalizer g (AlgHom.id k C) _).mp s.property
    have hz := (AlgHom.congr_fun hcomm (s : C)).symm
    simp only [AlgHom.comp_apply, hs] at hz
    let w : LinearMap.eqLocus (g.toLinearMap.baseChange H) (LinearMap.id.baseChange H) :=
      ⟨c (s : C), by
        change (Algebra.TensorProduct.map (AlgHom.id k H) g) (c (s : C)) =
          (LinearMap.id : C →ₗ[k] C).baseChange H (c (s : C))
        simpa only [LinearMap.baseChange_id, LinearMap.id_apply] using hz⟩
    refine ⟨(fixedTensorEquiv g).symm w, ?_⟩
    change fixedTensorInclusion g ((fixedTensorEquiv g).symm w) = c (s : C)
    exact (fixedTensorEquiv_val g _).symm.trans
      (congrArg Subtype.val ((fixedTensorEquiv g).apply_symm_apply w))
  let J := AlgEquiv.ofInjective I hinj
  let d := AlgHom.codRestrict (c.comp (twistFixed g).val) I.range hrange
  refine ⟨J.symm.toAlgHom.comp d, AlgHom.ext ?_⟩
  intro s
  exact congrArg Subtype.val (J.apply_symm_apply (d s))

end FixedCoaction

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance fixedCoactionQuotientRing : CommRing Q := inferInstance
local instance fixedCoactionQuotientAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 600000 in
private def twistRestrictedFixedLeftCoactionBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  let square := @twistRestrictedLeftCoactionEquivariant A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => restrictLeftCoaction _ _ (square hm hR)

/-- The restricted left coaction on the fixed residue algebra. -/
def twistRestrictedFixedLeftCoaction :=
  let binding := @twistRestrictedFixedLeftCoactionBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).val

/-- Inclusion on the acted-on factor recovers the whole scalar coaction. -/
def twistRestrictedFixedLeftCoactionCompInclusion :=
  let binding := @twistRestrictedFixedLeftCoactionBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).property

end LocalDensityMass.BasedLattice
