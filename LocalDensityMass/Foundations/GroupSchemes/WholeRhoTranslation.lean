import LocalDensityMass.Foundations.GroupSchemes.FormsConjugation

/-! Whole rho fibres through an formal unit.
This constructs no arbitrary-target or global rho section. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]
local instance translationEndAddGroup : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance translationFormsAddGroup : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A

theorem stableTensorUnits_mul_snd (g h : L.stableTensorUnits D R) :
    (g*h).val.val.snd=g.val.val.snd+h.val.val.snd+g.val.val.snd*h.val.val.snd := by
  change (g.val.val*h.val.val).snd=_
  have hg : g.val.val.toProd.1=(1:R) := g.val.property
  have hh : h.val.val.toProd.1=(1:R) := h.val.property
  simp only [Unitization.snd_mul,hg,hh,one_smul]
  abel

theorem stableTensorRhoDifference_zero :
    L.stableTensorRhoDifference D R 0=0 := by
  simp only [stableTensorRhoDifference,map_zero,add_zero]

theorem stableTensorUnits_rho_one :
    L.stableTensorRhoDifference D R
      (1 : L.stableTensorUnits D R).val.val.snd=0 :=
  L.stableTensorRhoDifference_zero D R

theorem stableTensorUnits_rho_mul (g h : L.stableTensorUnits D R) :
    L.stableTensorRhoDifference D R (g*h).val.val.snd=
      L.stableTensorRhoDifference D R h.val.val.snd+
        L.stableFormsConjugation D R h.val.val.snd
          (L.stableTensorRhoDifference D R g.val.val.snd) := by
  rw [L.stableTensorUnits_mul_snd D R]
  exact L.stableTensorRhoDifference_cocycle D _ _

/-- The complete point set translates to the entire rho fibre through u.
The ordinary unit u is the fibre's base point. No lift/section certificate is added. -/
def wholeRhoTranslatePointEquiv (u : L.stableTensorUnits D R) :
    (L.wholeRhoFibreRing D →ₐ[A] R) ≃
      {v : L.stableTensorUnits D R |
        L.stableTensorRhoDifference D R v.val.val.snd=
          L.stableTensorRhoDifference D R u.val.val.snd} := by
  have hinv : L.stableTensorRhoDifference D R (u⁻¹).val.val.snd+
      L.stableFormsConjugation D R (u⁻¹).val.val.snd
        (L.stableTensorRhoDifference D R u.val.val.snd)=0 := by
    have h := L.stableTensorUnits_rho_mul D R u (u⁻¹)
    simpa only [mul_inv_cancel,L.stableTensorUnits_rho_one D R] using h.symm
  let e : {g : L.stableTensorUnits D R |
        L.stableTensorRhoDifference D R g.val.val.snd=0} ≃
      {v : L.stableTensorUnits D R |
        L.stableTensorRhoDifference D R v.val.val.snd=
          L.stableTensorRhoDifference D R u.val.val.snd} :=
    { toFun := fun g => ⟨g.val*u,by
        change L.stableTensorRhoDifference D R (g.val*u).val.val.snd=
          L.stableTensorRhoDifference D R u.val.val.snd
        have hg : L.stableTensorRhoDifference D R g.val.val.val.snd=0 :=
          Set.mem_ofPred.mp g.property
        rw [L.stableTensorUnits_rho_mul D R g.val u,hg,map_zero,add_zero]⟩
      invFun := fun v => ⟨v.val*u⁻¹,by
        change L.stableTensorRhoDifference D R (v.val*u⁻¹).val.val.snd=0
        have hv : L.stableTensorRhoDifference D R v.val.val.val.snd=
            L.stableTensorRhoDifference D R u.val.val.snd := Set.mem_ofPred.mp v.property
        rw [L.stableTensorUnits_rho_mul D R v.val (u⁻¹),hv]
        exact hinv⟩
      left_inv := fun g => by
        apply Subtype.ext
        change (g.val*u)*u⁻¹=g.val
        rw [mul_assoc,mul_inv_cancel,mul_one]
      right_inv := fun v => by
        apply Subtype.ext
        change (v.val*u⁻¹)*u=v.val
        rw [mul_assoc,inv_mul_cancel,mul_one] }
  exact (L.wholeRhoFibrePointEquiv D R).trans e

theorem wholeRhoTranslatePoint_card (u : L.stableTensorUnits D R) :
    Nat.card {v : L.stableTensorUnits D R |
      L.stableTensorRhoDifference D R v.val.val.snd=
        L.stableTensorRhoDifference D R u.val.val.snd}=
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] R) :=
  Nat.card_congr (L.wholeRhoTranslatePointEquiv D R u).symm
end LocalDensityMass.BasedLattice
