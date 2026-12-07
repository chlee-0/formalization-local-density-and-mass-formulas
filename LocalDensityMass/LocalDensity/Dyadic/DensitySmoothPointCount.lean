import LocalDensityMass.LocalDensity.Dyadic.DensityKernelCoefficients
import LocalDensityMass.Foundations.LatticeTheory.IntegralFixedCoefficients
import LocalDensityMass.Foundations.GroupSchemes.WholeRhoModelIso
import Mathlib.RingTheory.Derivation.ToSquareZero

/-! Literal smooth-model lifting fibres before the density normalization. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.DensitySmoothCounts
universe u
variable {A B C T : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra A B] [Algebra A C] [Algebra A T]

/-- The quotient by the entire kernel detects exactly the reduction equation. -/
theorem quotient_comp_eq_iff (red : C →ₐ[A] T) (g h : B →ₐ[A] C) :
    (Ideal.Quotient.mkₐ A (RingHom.ker red.toRingHom)).comp g =
      (Ideal.Quotient.mkₐ A (RingHom.ker red.toRingHom)).comp h ↔ red.comp g = red.comp h := by
  constructor
  · intro he
    ext x
    have hx := Ideal.Quotient.eq.mp (AlgHom.congr_fun he x)
    change red (g x-h x)=0 at hx
    have hh : red (g x)=red (h x) := sub_eq_zero.mp (by simpa only [map_sub] using hx)
    simpa only [AlgHom.comp_apply] using hh
  · intro he
    ext x
    apply Ideal.Quotient.eq.mpr
    change red (g x-h x)=0
    have hx : red (g x)=red (h x) := by simpa only [AlgHom.comp_apply] using AlgHom.congr_fun he x
    rw [map_sub,hx,sub_self]

/-- The universal-derivation and square-zero-lift equivalences count the same whole fibre. -/
theorem pointFiber_card (red : C →ₐ[A] T)
    (hI : (RingHom.ker red.toRingHom)^2=⊥) (d : ℕ)
    (b : Module.Basis (Fin d) B Ω[B⁄A]) (φ : B →ₐ[A] C) :
    Nat.card {g : B →ₐ[A] C // red.comp g=red.comp φ} =
      Nat.card (RingHom.ker red.toRingHom) ^ d := by
  let I := RingHom.ker red.toRingHom
  letI : Algebra B C := φ.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algHom φ
  let e₁ : (Fin d → I) ≃ Derivation A B I := (b.constr B).toEquiv.trans (KaehlerDifferential.linearMapEquivDerivation A B).toEquiv
  let e₂ := derivationToSquareZeroEquivLift I hI (R := A) (A := B)
  let e₃ : {g : B →ₐ[A] C // (Ideal.Quotient.mkₐ A I).comp g = IsScalarTower.toAlgHom A B (C ⧸ I)} ≃
      {g : B →ₐ[A] C // red.comp g=red.comp φ} :=
    { toFun := fun g => ⟨g.val,(quotient_comp_eq_iff red g.val φ).mp (by
        convert g.property using 1 <;> ext x <;> rfl)⟩
      invFun := fun g => ⟨g.val,by
        have hh := (quotient_comp_eq_iff red g.val φ).mpr g.property
        convert hh using 1 <;> ext x <;> rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Nat.card {g : B →ₐ[A] C // red.comp g=red.comp φ} = Nat.card (Fin d → I) :=
      (Nat.card_congr (e₁.trans (e₂.trans e₃))).symm
    _ = Nat.card I ^ d := by rw [Nat.card_fun,Nat.card_fin]
end LocalDensityMass.DensitySmoothCounts

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

include hm in
/-- Every smooth-stage point has exactly q^d successor lifts.
The invariant frame and formal smoothness are supplied internally. -/
theorem density_stagePointFiber_card (r : ℕ) (hr : 0<r)
    (p : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer r) :
    Nat.card {g : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer (r+1) //
      (D.densityQuotientReduction r).comp g=p} = Nat.card κ ^ (n*(n-1)/2) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : Algebra.Smooth A B := L.geometricDilatationStage_smooth_of_initial_le D m hm
  let red := D.densityQuotientReduction r
  have hnil : IsNilpotent (RingHom.ker red.toRingHom) :=
    ⟨2,D.density_quotientReduction_kernel_sq_zero r hr⟩
  let φ := Algebra.FormallySmooth.liftOfSurjective p red
    (D.density_quotientReduction_surjective r) hnil
  have hφ : red.comp φ=p := by
    ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply p red
      (D.density_quotientReduction_surjective r) hnil x
  rw [←hφ]
  exact (DensitySmoothCounts.pointFiber_card red
    (D.density_quotientReduction_kernel_sq_zero r hr) (n*(n-1)/2)
    (L.integralInvariantBasis D m hm) φ).trans
      (congrArg (fun q : ℕ => q^(n*(n-1)/2)) (D.density_kernelCoefficient_card r).2)

include hm in
/-- Smooth-stage point sets at every coefficient level are finite. -/
theorem density_stagePoint_finite (r : ℕ) :
    Finite ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer r) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : Algebra.Smooth A B := L.geometricDilatationStage_smooth_of_initial_le D m hm
  letI : Finite (CongruenceRing D.uniformizer r) := D.quotient_finite r
  exact FiniteAffinePoints.finiteAlgebraHom A B (CongruenceRing D.uniformizer r)

include hm in
/-- Partition the entire point set by its reduction fibres. -/
theorem density_stagePoint_card_succ (r : ℕ) (hr : 0<r) :
    Nat.card ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer (r+1)) =
      Nat.card ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer r) *
        Nat.card κ ^ (n*(n-1)/2) := by
  classical
  let B := (L.geometricDilatationStage D m).carrier
  let P := B →ₐ[A] CongruenceRing D.uniformizer r
  let Q := B →ₐ[A] CongruenceRing D.uniformizer (r+1)
  letI : Finite P := L.density_stagePoint_finite D m hm r
  letI : Finite Q := L.density_stagePoint_finite D m hm (r+1)
  letI : Fintype P := Fintype.ofFinite P
  let f : Q → P := fun g => (D.densityQuotientReduction r).comp g
  calc
    Nat.card Q = Nat.card (Σ p : P, {g : Q // f g=p}) := (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ p : P, Nat.card {g : Q // f g=p} := Nat.card_sigma
    _ = ∑ _p : P, Nat.card κ ^ (n*(n-1)/2) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact L.density_stagePointFiber_card D m hm r hr p
    _ = Nat.card P * Nat.card κ ^ (n*(n-1)/2) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]

include hm in
/-- Iterate the exact successor count from the first residue level. -/
theorem density_stagePoint_card (r : ℕ) (hr : 0<r) :
    Nat.card ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer r) =
      Nat.card ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) *
        Nat.card κ ^ ((r-1)*(n*(n-1)/2)) := by
  have h (k : ℕ) :
      Nat.card ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer (k+1)) =
        Nat.card ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) *
          Nat.card κ ^ (k*(n*(n-1)/2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k.succ+1=(k+1)+1 by omega,
        L.density_stagePoint_card_succ D m hm (k+1) (by omega),ih]
      rw [Nat.succ_mul,Nat.pow_add,mul_assoc]
  cases r with
  | zero => omega
  | succ k => simpa using h k

/-- The entire Cho point count has the same smooth growth.
The model algebra equivalence supplies both point bijections internally. -/
theorem density_Point_card (r : ℕ) (hr : 0<r) :
    Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) =
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1) *
        Nat.card κ ^ ((r-1)*(n*(n-1)/2)) := by
  let m := L.geometricDilatationStage_identityDefect D 0
  let e := L.wholeRhoSourceAlgEquiv D m (le_refl m)
  have hc (k : ℕ) :
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer k) =
        Nat.card ((L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer k) :=
    Nat.card_congr (AlgEquiv.arrowCongr e (AlgEquiv.refl))
  rw [hc r,hc 1]
  exact L.density_stagePoint_card D m (le_refl m) r hr
end LocalDensityMass.BasedLattice
