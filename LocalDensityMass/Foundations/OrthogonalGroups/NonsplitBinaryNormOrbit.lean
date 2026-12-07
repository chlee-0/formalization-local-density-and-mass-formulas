import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticSymmetryCorrections
import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceNonsplitCount
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Nonzero norm levels in the same nonsplit binary quadratic space.
This reduces the full binary group base to its vector stabilizer;
the stabilizer order two and the closed group order remain separate. -/
noncomputable section
open Module
universe u
namespace LocalDensityMass.Quadratic
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

/-- Anisotropy makes a nontrivial equal-norm difference nonsingular, so one
Q symmetry suffices. No finite-field or finite-dimension premise. -/
theorem anisotropic_orthogonal_orbit (Q : QuadraticForm k V) (hQ : Q.Anisotropic)
    (e : V) : MulAction.orbit (orthogonalGroup Q) e = {v : V | Q v = Q e} := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact g.property e
  · intro hy
    by_cases hye : y = e
    · subst y
      exact ⟨1,rfl⟩
    have hp : QuadraticMap.polar Q e y ≠ 0 := by
      rw [← equal_norm_difference Q e y hy.symm]
      intro hz
      exact hye (sub_eq_zero.mp (hQ _ hz))
    exact ⟨quadraticSymmetry Q (y-e) ((equal_norm_difference Q e y hy.symm).symm ▸ hp),
      quadraticSymmetry_send Q e y hy.symm hp⟩

end LocalDensityMass.Quadratic
namespace LocalDensityMass
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Nonsplit binary Q is anisotropic, and every nonzero value has
exactly q+1 vectors. No caller normalization, basis or count certificate. -/
theorem nonsplit_binary_anisotropic_card_level (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (hdim : finrank k V = 2)
    (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    Q.Anisotropic ∧ ∀ a : k, a ≠ 0 → Nat.card {v : V // Q v = a} = Nat.card k + 1 := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  have hz : Nat.card {v : V // Q v = 0 ∧ v ≠ 0} = 0 := by
    simpa using FiniteTrace.card_nonzero_quadratic_zero_of_not_isSplit Q hB 1
      (by simpa using hdim) (by decide) hns
  have hQ : Q.Anisotropic := by
    intro v hv
    by_contra hn
    letI : IsEmpty {v : V // Q v = 0 ∧ v ≠ 0} := Finite.card_eq_zero_iff.mp hz
    exact isEmptyElim (⟨v,hv,hn⟩ : {v : V // Q v = 0 ∧ v ≠ 0})
  refine ⟨hQ,?_⟩
  intro a ha
  let S := {v : V // Q v = a}
  let F : kˣ × S → {v : V // v ≠ 0} := fun p =>
    ⟨(p.1 : k) • p.2.val, smul_ne_zero p.1.ne_zero
      (fun h => ha (p.2.property.symm.trans (h ▸ Q.map_zero)))⟩
  have hinj : Function.Injective F := by
    rintro ⟨c,v⟩ ⟨d,w⟩ h
    have hn := congrArg (fun z : {v : V // v ≠ 0} => Q z.val) h
    change Q ((c:k) • v.val) = Q ((d:k) • w.val) at hn
    rw [Q.map_smul, Q.map_smul, v.property, w.property] at hn
    simp only [smul_eq_mul, ← pow_two] at hn
    have hcd : c = d := Units.ext (CharTwo.sq_injective (mul_right_cancel₀ ha hn))
    subst d
    refine Prod.ext rfl (Subtype.ext ?_)
    have hv := congrArg (fun z : {v : V // v ≠ 0} => z.val) h
    change (c:k) • v.val = (c:k) • w.val at hv
    simpa [smul_smul] using congrArg (fun z : V => (↑(c⁻¹):k) • z) hv
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨c,hc⟩ := isSquare_of_charTwo' (Q x.val / a)
    have hc2 : c^2 * a = Q x.val := by
      rw [pow_two, ← hc, div_mul_cancel₀ _ ha]
    have hc0 : c ≠ 0 := by
      intro h
      apply x.property
      apply hQ
      rw [← hc2,h]
      simp
    have hn : Q (c⁻¹ • x.val) = a := by
      rw [Q.map_smul]
      change (c⁻¹ * c⁻¹) * Q x.val = a
      rw [← hc2]
      field_simp
    refine ⟨(Units.mk0 c hc0, ⟨c⁻¹ • x.val,hn⟩), ?_⟩
    apply Subtype.ext
    change c • (c⁻¹ • x.val) = x.val
    rw [smul_smul,mul_inv_cancel₀ hc0,one_smul]
  let E := Equiv.ofBijective F ⟨hinj,hsurj⟩
  have hV : Nat.card V = Nat.card k ^ 2 := by
    calc
      _ = Nat.card (Fin (finrank k V) → k) :=
        Nat.card_congr (Module.finBasis k V).equivFun.toEquiv
      _ = _ := by rw [Nat.card_fun,Nat.card_fin,hdim]
  have hnz : Nat.card {v : V // v ≠ 0} = Nat.card V - 1 := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  have hc := Nat.card_congr E
  rw [Nat.card_prod,Nat.card_units,hnz,hV] at hc
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hs : Nat.card k - 1 + 1 = Nat.card k := by omega
  have hp : 1 ≤ Nat.card k ^ 2 := by nlinarith
  have ht : Nat.card k ^ 2 - 1 + 1 = Nat.card k ^ 2 := by omega
  have hf : (Nat.card k - 1) * (Nat.card k + 1) = Nat.card k ^ 2 - 1 := by nlinarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) (hc.trans hf.symm)

/-- Choose Q(e)=1 internally and count the same full group by its vector orbit and stabilizer. The latter's order is not a caller certificate. -/
theorem exists_nonsplit_binary_norm_stabilizer_recurrence (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (hdim : finrank k V = 2)
    (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    ∃ e : V, Q e = 1 ∧ Nat.card (Quadratic.orthogonalGroup Q) =
      (Nat.card k + 1) * Nat.card (MulAction.stabilizer (Quadratic.orthogonalGroup Q) e) := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  obtain ⟨hQ,hcard⟩ := nonsplit_binary_anisotropic_card_level Q hB hdim hns
  have hpos : 0 < Nat.card {v : V // Q v = 1} := by rw [hcard 1 one_ne_zero]; omega
  obtain ⟨e⟩ := Finite.card_pos_iff.mp hpos
  have ho := Quadratic.anisotropic_orthogonal_orbit Q hQ e.val
  rw [e.property] at ho
  refine ⟨e.val,e.property,?_⟩
  calc
    _ = Nat.card (MulAction.orbit (Quadratic.orthogonalGroup Q) e.val ×
        MulAction.stabilizer (Quadratic.orthogonalGroup Q) e.val) :=
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
        (Quadratic.orthogonalGroup Q) e.val).symm
    _ = _ := by
      rw [Nat.card_prod,ho]
      exact congrArg (fun n : ℕ => n *
        Nat.card (MulAction.stabilizer (Quadratic.orthogonalGroup Q) e.val))
          (hcard 1 one_ne_zero)

end LocalDensityMass
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same nonsplit binary residual Q, internally chosen Q=1 vector,
and full-group/vector-stabilizer recurrence. -/
theorem density_residualNonsplitBinary_norm_stabilizer_recurrence (i : ℕ)
    (hdim : L.residualDimension D i = 2)
    (hns : letI := L.residualModule D i
      ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    letI := L.residualModule D i
    ∃ e : L.Residual D i, L.residualQuadratic D i e = 1 ∧
      Nat.card (L.residualOrthogonalGroup D i) = (Nat.card κ + 1) *
        Nat.card (MulAction.stabilizer (L.residualOrthogonalGroup D i) e) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hp : Even (finrank κ (L.Residual D i)) := ⟨1,by change L.residualDimension D i = _; omega⟩
  have hk := Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB := hr.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact exists_nonsplit_binary_norm_stabilizer_recurrence (L.residualQuadratic D i) hB hdim hns

end LocalDensityMass.BasedLattice
