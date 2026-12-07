import LocalDensityMass.Foundations.OrthogonalGroups.SplitOrthogonalPairRecurrence
import LocalDensityMass.Lattice.HyperbolicPlaneOrthogonalOrder

/-! Closed positive split even orders for full O of the same quadratic form.
The singular pair and every complement used in induction are internal. -/
noncomputable section
open Module Submodule
open scoped BigOperators
universe u
namespace LocalDensityMass

private theorem splitNonzero_card {k V : Type u} [Field k] [Fintype k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
    (r : ℕ) (hdim : finrank k V = 2*r)
    (hs : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    Nat.card {v : V // Q v = 0 ∧ v ≠ 0} =
      (Nat.card k ^ r - 1) * (Nat.card k ^ (r-1) + 1) := by
  obtain ⟨I⟩ := isSplit_hyperbolicIsometry Q r hB hdim hs
  let I0 : {z : Fin r → k × k //
      (QuadraticMap.pi (fun _ : Fin r =>
        QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))) z = 0 ∧ z ≠ 0} ≃
      {v : V // Q v = 0 ∧ v ≠ 0} :=
    I.toLinearEquiv.toEquiv.subtypeEquiv (fun z => by
      have hI0 : I z = 0 ↔ z = 0 :=
        ⟨fun hz => I.injective (hz.trans I.map_zero.symm),
          fun hz => by subst z; exact I.toLinearEquiv.map_zero⟩
      change _ = 0 ∧ z ≠ 0 ↔ Q (I z) = 0 ∧ I z ≠ 0
      rw [I.map_app z]
      exact and_congr Iff.rfl (not_congr hI0).symm)
  exact (Nat.card_congr I0).symm.trans (hyperbolic_nonzeroZero_card k r)

private theorem splitPair_exists {k V : Type u} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
    (r : ℕ) (hr : 0 < r) (hdim : finrank k V = 2*r)
    (hs : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    ∃ e f : V, Q e = 0 ∧ Q f = 0 ∧ Q.polarBilin e f = 1 := by
  obtain ⟨W,hW,hQ⟩ := hs
  have hpos : 0 < finrank k W := by rw [hW,hdim]; omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv0 : (v : V) ≠ 0 := by
    intro h
    apply hv
    exact Subtype.ext h
  obtain ⟨f,hf,hef⟩ := nondegenerate_exists_singularPartner Q hB v hv0 (hQ v)
  exact ⟨v,f,hQ v,hf,hef⟩

private theorem splitOrder_step (q : ℤ) (r : ℕ) :
    ((q^(r+2)-1) * (q^(r+2-1)+1) * q^(2*(r+1))) *
      (2*q^(r*(r+1))*(q^(r+1)-1) *
        ∏ j ∈ Finset.range r, (q^(2*(j+1))-1)) =
      2*q^((r+1)*(r+2))*(q^(r+2)-1) *
        ∏ j ∈ Finset.range (r+1), (q^(2*(j+1))-1) := by
  rw [show r+2-1 = r+1 by omega, Finset.prod_range_succ]
  have hexp : 2*(r+1) + r*(r+1) = (r+1)*(r+2) := by ring
  have hp : q^((r+1)*(r+2)) = q^(2*(r+1))*q^(r*(r+1)) := by
    rw [← pow_add, hexp]
  rw [hp]
  simp_rw [show 2*(r+1) = (r+1)*2 by omega, pow_mul]
  ring

private theorem positiveSplitOrder (k : Type u) [Field k] [Fintype k] [CharP k 2]
    (r : ℕ) : ∀ {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
      (hdim : finrank k V = 2*(r+1))
      (hs : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q),
      (Nat.card (Quadratic.orthogonalGroup Q) : ℤ) =
        2*(Nat.card k : ℤ)^(r*(r+1))*((Nat.card k : ℤ)^(r+1)-1) *
          ∏ j ∈ Finset.range r, ((Nat.card k : ℤ)^(2*(j+1))-1) := by
  induction r with
  | zero =>
    intro V _ _ _ Q hB hdim hs
    obtain ⟨I⟩ := isSplit_hyperbolicIsometry Q 1 hB (by simpa using hdim) hs
    let p : (QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k)).IsometryEquiv
        (QuadraticMap.pi (fun _ : Fin 1 =>
          QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))) :=
      { toLinearEquiv := (LinearEquiv.funUnique (Fin 1) k (k × k)).symm
        map_app' := by intro x; simp [QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply] }
    have hc : Nat.card (Quadratic.orthogonalGroup Q) = 2*(Nat.card k-1) :=
      (Nat.card_congr (p.trans I).orthogonalGroupCongr.toEquiv).symm.trans
        (hyperbolicPlane_orthogonal_card k)
    have hq : 1 ≤ Nat.card k := Nat.succ_le_of_lt Nat.card_pos
    have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hc
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hq, Nat.cast_one] at hcZ
    simpa using hcZ
  | succ r ih =>
    intro V _ _ _ Q hB hdim hs
    obtain ⟨e,f,he,hf,hef⟩ := splitPair_exists Q hB (r+2) (by omega) hdim hs
    let C := LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))
    obtain ⟨_,_,hCN,hCd⟩ := Quadratic.nondegenerate_polarPair_stabilizer_equiv Q hB e f hef
    change finrank k C + 2 = finrank k V at hCd
    have hdC : finrank k C = 2*(r+1) := by omega
    have hsC : ClassicalCriteria.FiniteQuadraticOrders.IsSplit (Q.comp C.subtype) :=
      (isSplit_iff_hyperbolicComplement Q hB (r+2) hdim e f he hf hef).mp hs
    have hc := isSplit_orthogonal_card_singular_recurrence Q hB (r+2) hdim hs e f he hf hef
    rw [splitNonzero_card Q hB (r+2) hdim hs] at hc
    have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hc
    have hqp : 1 ≤ Nat.card k ^ (r+2) := by
      have hp : 0 < Nat.card k ^ (r+2) := pow_pos Nat.card_pos _
      omega
    simp only [Nat.cast_mul, Nat.cast_sub hqp, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hcZ
    have hexp : finrank k V - 2 = 2*(r+1) := by omega
    rw [hexp, ih (Q.comp C.subtype) hCN hdC hsC] at hcZ
    exact hcZ.trans (splitOrder_step (Nat.card k) r)

/-- The positive split even portion of the classical order criterion:
full O of the same Q, with its sign. Polar regularity and all pair,
complement, orbit and counting data are derived internally. -/
theorem isSplit_orthogonal_card {k V : Type u} [Field k] [Fintype k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hQ : Quadratic.radical Q = ⊥)
    (r : ℕ) (hr : 0 < r) (hdim : finrank k V = 2*r)
    (hs : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    (Nat.card (Quadratic.orthogonalGroup Q) : ℤ) =
      2*(Nat.card k : ℤ)^(r*(r-1))*((Nat.card k : ℤ)^r-
        ClassicalCriteria.FiniteQuadraticOrders.sign Q) *
          ∏ j ∈ Finset.range (r-1), ((Nat.card k : ℤ)^(2*(j+1))-1) := by
  have hp : Even (finrank k V) := ⟨r, by omega⟩
  have hk : LinearMap.ker Q.polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even Q hQ hp
  have hrefl : LinearMap.BilinForm.IsRefl Q.polarBilin :=
    fun x y h => (QuadraticMap.polar_comm Q y x).trans h
  have hB : Q.polarBilin.Nondegenerate :=
    hrefl.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  cases r with
  | zero => omega
  | succ s =>
    have h := positiveSplitOrder k s Q hB hdim hs
    simpa only [Nat.add_sub_cancel, Nat.mul_comm,
      ClassicalCriteria.FiniteQuadraticOrders.sign, if_pos hs] using h

end LocalDensityMass
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Closed full residual order at every positive even split residual.
The sign is retained. No caller pair or the characteristic-two isometry order criterion is needed. -/
theorem lattice_density_residualSplit_orthogonal_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hpos : 0 < L.residualDimension D i)
    (hs : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    letI := L.residualModule D i
    (Nat.card (L.residualOrthogonalGroup D i) : ℤ) =
      2*(Nat.card κ : ℤ)^((L.residualDimension D i/2)*(L.residualDimension D i/2-1))*
        ((Nat.card κ : ℤ)^(L.residualDimension D i/2)-
          ClassicalCriteria.FiniteQuadraticOrders.sign (L.residualQuadratic D i)) *
        ∏ j ∈ Finset.range (L.residualDimension D i/2-1),
          ((Nat.card κ : ℤ)^(2*(j+1))-1) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : finrank κ (L.Residual D i) = 2*(L.residualDimension D i/2) := by
    change L.residualDimension D i = 2*(L.residualDimension D i/2)
    omega
  exact isSplit_orthogonal_card (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) _ (by omega) hd hs

end LocalDensityMass.BasedLattice
