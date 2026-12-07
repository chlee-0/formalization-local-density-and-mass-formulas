import LocalDensityMass.Lattice.IsSplitHyperbolicCharacterization
import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-! The even residual quotient has the split model exactly
when its IsSplit predicate holds. Its full orthogonal group and cardinal
are transported along the quadratic isometry. No order formula is used. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Even parity supplies full polar nondegeneracy and the half-dimension
internally. The zero residual quotient is included. -/
theorem density_residualIsSplit_iff_hyperbolicIsometry (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0) :
    letI := L.residualModule D i
    ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i) ↔
      Nonempty ((QuadraticMap.pi (fun _ : Fin (L.residualDimension D i / 2) =>
        QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))).IsometryEquiv
          (L.residualQuadratic D i)) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : Module.finrank κ (L.Residual D i) = 2 * (L.residualDimension D i / 2) := by
    change L.residualDimension D i = 2 * (L.residualDimension D i / 2)
    omega
  have he : Even (Module.finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) he
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact isSplit_iff_hyperbolicIsometry (L.residualQuadratic D i) _ hB hd

/-- Splitness of the same residual form gives an equivalence of
full orthogonal groups through the hyperbolic model. -/
theorem density_residualSplitOrthogonalEquiv (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    letI := L.residualModule D i
    Nonempty (Quadratic.orthogonalGroup (QuadraticMap.pi
      (fun _ : Fin (L.residualDimension D i / 2) =>
        QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))) ≃*
          L.residualOrthogonalGroup D i) := by
  letI := L.residualModule D i
  obtain ⟨e⟩ := (L.density_residualIsSplit_iff_hyperbolicIsometry D i heven).mp hsplit
  exact ⟨e.orthogonalGroupCongr⟩

/-- Cardinal comparison for the full residual orthogonal group;
this is a transport equality, without a finite orthogonal-order formula. -/
theorem density_residualSplitOrthogonal_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    letI := L.residualModule D i
    Nat.card (L.residualOrthogonalGroup D i) =
      Nat.card (Quadratic.orthogonalGroup (QuadraticMap.pi
        (fun _ : Fin (L.residualDimension D i / 2) =>
          QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ)))) := by
  letI := L.residualModule D i
  obtain ⟨e⟩ := L.density_residualSplitOrthogonalEquiv D i heven hsplit
  exact (Nat.card_congr e.toEquiv).symm

end LocalDensityMass.BasedLattice
