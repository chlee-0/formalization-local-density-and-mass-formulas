import LocalDensityMass.Geometry.Kernel.SchemeKernel.AdicSquareZeroKernel
import LocalDensityMass.Foundations.FiniteGroups.SquareZeroCyclicLift
import LocalDensityMass.Geometry.Smoothening.GroupSmoothness
import LocalDensityMass.Lattice.UnramifiedLatticeBasic

/-! Terminal smooth-group odd-prime order lifts across every
positive successor adic quotient of a local finite etale extension. This is a
one-step result; compatible complete lifts and mu_l scheme morphisms stay open. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance cyclicStepSourceGroup :
    GrpObj (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group

include D
omit [IsAdicComplete (maximalIdeal A) A] in
/-- Receiving maximal ideal contains2. This is derived from the reduction and local finite-etale residue scalars, not a CharP O premise. -/
theorem localEtale_two_mem_maximalIdeal (O : Type u) [CommRing O] [Algebra A O]
    [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O] : (2 : O) ∈ maximalIdeal O := by
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (2 : ResidueField O) = 0
  exact CharP.cast_eq_zero (ResidueField O) 2

include hm
/-- Every positive adic successor has an exact-order whole
group point lift. Both full quotient coordinates/scalars retained.
No ordinary point-lift/torsion-correction/square-zero/2-annihilator certificate. -/
theorem adic_prime_order_step (O : Type u) [CommRing O] [Algebra A O]
    [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    (r : ℕ) (hr : 1 ≤ r) (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)
    (x : AffineEtaleReduction.affine (A := A) (O ⧸ (maximalIdeal O) ^ r) ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hx : orderOf x = l) :
    ∃ g : AffineEtaleReduction.affine (A := A) (O ⧸ (maximalIdeal O) ^ (r + 1)) ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier,
      AffineEtaleReduction.pointsMap (L.geometricDilatationStage D m).carrier
        (AdicSquareZeroKernel.transitionAlgebra (A := A) (maximalIdeal O) r) g = x ∧
      g ^ l = 1 ∧ orderOf g = l := by
  let R := (L.geometricDilatationStage D m).carrier
  letI : Algebra.Smooth A R := L.geometricDilatationStage_smooth_of_initial_le D m hm
  let J := maximalIdeal O
  let ρ := AdicSquareZeroKernel.transitionAlgebra (A := A) J r
  have hk : RingHom.ker ρ.toRingHom = AdicSquareZeroKernel.stepIdeal J r :=
    AdicSquareZeroKernel.kernel_eq J r
  have hsq : (RingHom.ker ρ.toRingHom) ^ 2 = ⊥ := hk ▸ AdicSquareZeroKernel.square_zero J r hr
  have htwo : ∀ a ∈ RingHom.ker ρ.toRingHom, (2 : O ⧸ J ^ (r + 1)) * a = 0 := by
    rw [hk]
    exact AdicSquareZeroKernel.two_annihilates J r (localEtale_two_mem_maximalIdeal D O)
  exact SquareZeroCyclicLift.exists_prime_order_lift_of_surjective R ρ
    (AdicSquareZeroKernel.transition_surjective J r) hsq htwo l hl hne x hx
end LocalDensityMass.BasedLattice
