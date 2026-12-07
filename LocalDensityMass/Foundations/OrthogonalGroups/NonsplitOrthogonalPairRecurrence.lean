import LocalDensityMass.Foundations.GroupSchemes.SingularPairTransitivity
import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceNonsplitCount
import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceNonzero
import LocalDensityMass.Lattice.HyperbolicComplementSplit
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The nonsplit full-group recurrence at the polar complement.
The high-rank endpoints construct the pair internally. The anisotropic binary
full-group base and the resulting closed order are separate obligations. -/
noncomputable section
open Module Submodule
universe u
namespace LocalDensityMass
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

/-- The full quadratic group orbit contains exactly all normalized
singular ordered pairs. No finite-dimensional, finite-field or split premise. -/
theorem nondegenerate_singularPair_orbit (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (e f : V)
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    MulAction.orbit (Quadratic.orthogonalGroup Q) (e,f) =
      {p : V × V | Q p.1 = 0 ∧ Q p.2 = 0 ∧ Q.polarBilin p.1 p.2 = 1} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    change Q (g.val e) = 0 ∧ Q (g.val f) = 0 ∧
      Q.polarBilin (g.val e) (g.val f) = 1
    exact ⟨(g.property e).trans he, (g.property f).trans hf,
      ((Quadratic.orthogonalIsometry g).polar_apply e f).trans hef⟩
  · intro hp
    obtain ⟨g,hge,hgf⟩ := Quadratic.exists_orthogonal_map_singularPair Q hB
      e f p.1 p.2 he hf hef hp.1 hp.2.1 hp.2.2
    exact ⟨g, Prod.ext hge hgf⟩

/-- Full O of the same Q equals all singular pairs times full O of their
polar complement. Nat.card does not assert finiteness for infinite k. -/
theorem nondegenerate_orthogonal_card_pair_recurrence [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate) (e f : V)
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    Nat.card (Quadratic.orthogonalGroup Q) =
      Nat.card {p : V × V // Q p.1 = 0 ∧ Q p.2 = 0 ∧ Q.polarBilin p.1 p.2 = 1} *
        Nat.card (Quadratic.orthogonalGroup (Q.comp
          (LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))).subtype)) := by
  calc
    _ = Nat.card (MulAction.orbit (Quadratic.orthogonalGroup Q) (e,f) ×
        MulAction.stabilizer (Quadratic.orthogonalGroup Q) (e,f)) :=
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
        (Quadratic.orthogonalGroup Q) (e,f)).symm
    _ = _ := by
      rw [Nat.card_prod, nondegenerate_singularPair_orbit Q hB e f he hf hef,
        Quadratic.nondegenerate_polarPair_stabilizer_card Q hB e f hef]
      rfl

/-- In nonsplit dimension at least four, a pair and its complement
are constructed. Regularity, dimension drop, nonsplitness and the full
group recurrence are outputs, with no caller pair or orbit certificate. -/
theorem exists_nonsplit_orthogonal_pair_recurrence [Fintype k] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : finrank k V = 2 * r) (hr : 2 ≤ r)
    (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    ∃ e f : V, Q e = 0 ∧ Q f = 0 ∧ Q.polarBilin e f = 1 ∧
      let C := LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))
      (Q.comp C.subtype).polarBilin.Nondegenerate ∧
        finrank k C = 2 * (r - 1) ∧
        ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit (Q.comp C.subtype) ∧
        Nat.card (Quadratic.orthogonalGroup Q) =
          ((Nat.card k ^ (r - 1) - 1) * (Nat.card k ^ r + 1) *
            Nat.card k ^ (2 * r - 2)) *
              Nat.card (Quadratic.orthogonalGroup (Q.comp C.subtype)) := by
  obtain ⟨e,he0,he⟩ := FiniteTrace.exists_nonzero_quadratic_zero Q hB r hdim hr
  obtain ⟨f,hf,hef⟩ := nondegenerate_exists_singularPartner Q hB e he0 he
  let C := LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))
  obtain ⟨_,_,hCN,hCd⟩ := Quadratic.nondegenerate_polarPair_stabilizer_equiv Q hB e f hef
  change (Q.comp C.subtype).polarBilin.Nondegenerate at hCN
  change finrank k C + 2 = finrank k V at hCd
  have hdrop : finrank k C = 2 * (r - 1) := by omega
  refine ⟨e,f,he,hf,hef,hCN,hdrop,?_,?_⟩
  · intro hs
    exact hns ((isSplit_iff_hyperbolicComplement Q hB r hdim e f he hf hef).mpr hs)
  · rw [nondegenerate_orthogonal_card_pair_recurrence Q hB e f he hf hef,
      nondegenerate_hyperbolicPair_card Q hB,
      FiniteTrace.card_nonzero_quadratic_zero_of_not_isSplit Q hB r hdim (by omega) hns,
      hdim]

end LocalDensityMass
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same even nonsplit residual full group has the explicit
recurrence at an pair/true complement. Dimension
at least four is essential. No anisotropic binary group order is asserted. -/
theorem density_residualNonsplit_exists_pair_recurrence (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hfour : 4 ≤ L.residualDimension D i)
    (hns : letI := L.residualModule D i
      ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    letI := L.residualModule D i
    ∃ e f : L.Residual D i, L.residualQuadratic D i e = 0 ∧
      L.residualQuadratic D i f = 0 ∧ (L.residualQuadratic D i).polarBilin e f = 1 ∧
      let C := LinearMap.BilinForm.orthogonal (L.residualQuadratic D i).polarBilin
        (span κ ({e,f} : Set (L.Residual D i)))
      ((L.residualQuadratic D i).comp C.subtype).polarBilin.Nondegenerate ∧
        finrank κ C = 2 * (L.residualDimension D i / 2 - 1) ∧
        ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit ((L.residualQuadratic D i).comp C.subtype) ∧
        Nat.card (L.residualOrthogonalGroup D i) =
          ((Nat.card κ ^ (L.residualDimension D i / 2 - 1) - 1) *
            (Nat.card κ ^ (L.residualDimension D i / 2) + 1) *
            Nat.card κ ^ (L.residualDimension D i - 2)) *
              Nat.card (Quadratic.orthogonalGroup ((L.residualQuadratic D i).comp C.subtype)) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : finrank κ (L.Residual D i) = 2 * (L.residualDimension D i / 2) := by
    change L.residualDimension D i = _
    omega
  have hp : Even (finrank κ (L.Residual D i)) := ⟨L.residualDimension D i / 2, by omega⟩
  have hk := Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB := hr.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  have h := exists_nonsplit_orthogonal_pair_recurrence (L.residualQuadratic D i) hB
    (L.residualDimension D i / 2) hd (by omega) hns
  have hd' : 2 * (L.residualDimension D i / 2) = L.residualDimension D i := by omega
  simpa only [hd'] using h

end LocalDensityMass.BasedLattice
