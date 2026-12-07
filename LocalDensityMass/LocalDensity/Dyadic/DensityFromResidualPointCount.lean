import LocalDensityMass.SourceDensityChoResiduePoints
import LocalDensityMass.Foundations.GroupCentres.SpecialFibreRationalCountSmoothnessAndCentre
import LocalDensityMass.Geometry.Kernel.IdentityComponent.ResidualKernelNumericDimensionSmoothness

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Actual source density after the SAME original component count.
Both general classical criteria are explicit and remain unproved. -/
theorem hasLocalDensity_of_reductiveCount
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    HasLocalDensity D L
      ((2 : ℝ) ^ ((L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups : ℤ)-1) *
        (Nat.card κ : ℝ) ^ (L.physicalLatticeExponent D-
          ((∑ j : ↑(L.residualIndices D),
            L.residualDimension D j.val * (L.residualDimension D j.val-1) / 2 : ℕ) : ℤ)) *
        (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductTarget D) : ℝ)) := by
  let q : ℝ := Nat.card κ
  let N : ℤ := L.physicalLatticeExponent D
  let d : ℕ := n*(n-1)/2
  let h : ℕ := ∑ j : ↑(L.residualIndices D),
    L.residualDimension D j.val * (L.residualDimension D j.val-1) / 2
  let beta : ℕ := L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  let CG := AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentResidueObject D m
  let CH := AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductTarget D
  have hq : q ≠ 0 := by
    change (Nat.card κ : ℝ) ≠ 0
    exact_mod_cast (Nat.card_pos (α := κ)).ne'
  have hcount : (Nat.card CG : ℝ) =
      (2 : ℝ)^beta*q^(d-h)*(Nat.card CH : ℝ) := by
    have hc := congrArg (fun z : ℕ => (z : ℝ))
      (L.special_fibre_rationalPoints_card_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    simpa only [CG,CH,beta,q,d,h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.card_eq_fintype_card] using hc
  obtain ⟨t,ht,hdim,hsub⟩ :=
    L.residualKernel_numeric_dimension_data_of_smoothness D m hm (AlgebraicClosure κ) Smoothness
  have hh : h ≤ d := hdim
  have hexp : N-(d : ℤ)+((d-h : ℕ) : ℤ)=N-(h : ℤ) := by
    rw [Nat.cast_sub hh]
    ring
  have hqm : q^(N-(d : ℤ))*q^(d-h)=q^(N-(h : ℤ)) := by
    rw [←zpow_natCast,←zpow_add₀ hq,hexp]
  have htwo : (1/2 : ℝ)*(2 : ℝ)^beta=(2 : ℝ)^((beta : ℤ)-1) := by
    rw [zpow_sub₀ (show (2 : ℝ) ≠ 0 by norm_num),zpow_natCast,zpow_one]
    ring
  have hvalue : (1/2 : ℝ)*q^(N-(d : ℤ))*(Nat.card CG : ℝ) =
      (2 : ℝ)^((beta : ℤ)-1)*q^(N-(h : ℤ))*(Nat.card CH : ℝ) := by
    rw [hcount]
    calc
      _ = ((1/2 : ℝ)*(2 : ℝ)^beta)*(q^(N-(d : ℤ))*q^(d-h))*(Nat.card CH : ℝ) := by ring
      _ = _ := by rw [htwo,hqm]
  have hd : HasLocalDensity D L ((1/2 : ℝ)*q^(N-(d : ℤ))*(Nat.card CG : ℝ)) :=
    L.sourceDensity_hasLocalDensity_original_model D m hm
  exact hvalue ▸ hd
end LocalDensityMass.BasedLattice
