import LocalDensityMass.Lattice.SplitHyperbolicPairTransitivity
import LocalDensityMass.Lattice.HyperbolicPairCount
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Orbit-stabilizer on the same full quadratic group and its complement.
The orbit is derived from pair transport, without a caller certificate. -/
noncomputable section
open Module Submodule
universe u
namespace LocalDensityMass
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

private theorem singularPair_orbit (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ) (hdim : finrank k V = 2*r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q)
    (e f : V) (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    MulAction.orbit (Quadratic.orthogonalGroup Q) (e,f) =
      {p : V × V | Q p.1 = 0 ∧ Q p.2 = 0 ∧ Q.polarBilin p.1 p.2 = 1} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    change Q (g.val e) = 0 ∧ Q (g.val f) = 0 ∧
      Q.polarBilin (g.val e) (g.val f) = 1
    refine ⟨(g.property e).trans he, (g.property f).trans hf, ?_⟩
    have hp : Q.polarBilin (g.val e) (g.val f) = Q.polarBilin e f := by
      change QuadraticMap.polar Q (g.val e) (g.val f) = QuadraticMap.polar Q e f
      simp only [QuadraticMap.polar, ← map_add]
      rw [g.property (e+f), g.property e, g.property f]
    exact hp.trans hef
  · intro hp
    obtain ⟨g,hge,hgf⟩ := isSplit_exists_orthogonal_map_singularPair Q hB r hdim
      hsplit e f p.1 p.2 he hf hef hp.1 hp.2.1 hp.2.2
    exact ⟨g, Prod.ext hge hgf⟩

/-- Full O(Q) is counted by all singular normalized ordered pairs
and full O of the polar complement of the GIVEN pair. This Nat.card
identity also allows infinite fields. It does not assert finiteness there. -/
theorem isSplit_orthogonal_card_pair_recurrence (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ) (hdim : finrank k V = 2*r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q)
    (e f : V) (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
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
      rw [Nat.card_prod, singularPair_orbit Q hB r hdim hsplit e f he hf hef,
        Quadratic.nondegenerate_polarPair_stabilizer_card Q hB e f hef]
      rfl

/-- Over a finite field the orbit factor is ALL nonzero singular vectors
times the intrinsic number of singular partners, with no orbit premise. -/
theorem isSplit_orthogonal_card_singular_recurrence [Fintype k]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
    (r : ℕ) (hdim : finrank k V = 2*r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q)
    (e f : V) (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    Nat.card (Quadratic.orthogonalGroup Q) =
      Nat.card {v : V // Q v = 0 ∧ v ≠ 0} * Nat.card k ^ (finrank k V - 2) *
        Nat.card (Quadratic.orthogonalGroup (Q.comp
          (LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))).subtype)) := by
  rw [isSplit_orthogonal_card_pair_recurrence Q hB r hdim hsplit e f he hf hef,
    nondegenerate_hyperbolicPair_card Q hB]

end LocalDensityMass
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same split even residual full group has the explicit
pair-count recurrence at its complement. Regularity and dimension are
derived internally. A GIVEN pair is required; zero complements are included. -/
theorem density_residualSplit_orthogonal_pair_recurrence (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i))
    (e f : L.Residual D i)
    (he : L.residualQuadratic D i e = 0) (hf : L.residualQuadratic D i f = 0)
    (hef : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e f = 1) :
    letI := L.residualModule D i
    let C := LinearMap.BilinForm.orthogonal (L.residualQuadratic D i).polarBilin
      (span κ ({e,f} : Set (L.Residual D i)))
    Nat.card (L.residualOrthogonalGroup D i) =
      ((Nat.card κ ^ (L.residualDimension D i / 2) - 1) *
        (Nat.card κ ^ (L.residualDimension D i / 2 - 1) + 1) *
        Nat.card κ ^ (L.residualDimension D i - 2)) *
          Nat.card (Quadratic.orthogonalGroup ((L.residualQuadratic D i).comp C.subtype)) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : finrank κ (L.Residual D i) = 2*(L.residualDimension D i / 2) := by
    change L.residualDimension D i = 2*(L.residualDimension D i / 2)
    omega
  have hp : Even (finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  rw [isSplit_orthogonal_card_pair_recurrence (L.residualQuadratic D i) hB _ hd
    hsplit e f he hf hef,
    L.density_residualSplit_hyperbolicPair_card D i heven hsplit]

end LocalDensityMass.BasedLattice
