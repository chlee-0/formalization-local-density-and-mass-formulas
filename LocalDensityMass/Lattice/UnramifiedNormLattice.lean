import LocalDensityMass.Lattice.UnramifiedLatticeBaseChange
import LocalDensityMass.Lattice.EtaleSquareBasis
import LocalDensityMass.Foundations.FlatDescent.FlatClosure

/-! Exact canonical norm-lattice base change. The squared integral basis is
constructed from étaleness; quadratic cross terms are divided only in the
DVR and the receiving domain. -/
noncomputable section
open Module TensorProduct IsLocalRing
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Every cross term of vectors in A_i lies in the literal ideal 2π^i. -/
theorem pairing_quadratic_sum_congruence {ι : Type*} (π : A) (i : ℕ)
    (s : Finset ι) (v : ι → L.pairingLattice π i) :
    (2 * π ^ i) ∣ L.Q (∑ j ∈ s, (v j).val) - ∑ j ∈ s, L.Q (v j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q, h]
  | @insert a s ha hs =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hp := L.Q_polar (v a).val (∑ j ∈ s, (v j).val)
    have hd := mul_dvd_mul_left 2 ((v a).property (∑ j ∈ s, (v j).val))
    convert dvd_add hs hd using 1
    dsimp [QuadraticMap.polar] at hp ⊢
    linear_combination hp

variable {O E : Type*} [CommRing O] [IsDomain O] [Algebra A O]
    [Field E] [Algebra O E] [IsFractionRing O E]
variable (hinj : Function.Injective (algebraMap A O))

/-- With a square basis, the norm condition descends in every coefficient; neither norm-lattice saturation nor residue ranks are used. -/
theorem scalarCoefficient_norm_mem {ι : Type*} [Fintype ι]
    (b c : Basis ι A O) (hc : ∀ j, c j = b j ^ 2) (π : A) (hπ : π ≠ 0) (i : ℕ)
    (x : (L.receivingLattice (E := E) hinj).normLattice (algebraMap A O π) i) (j : ι) :
    L.scalarCoefficient b x.val j ∈ L.normLattice π i := by
  classical
  let v : ι → L.pairingLattice π i := fun k =>
    ⟨L.scalarCoefficient b x.val k,
      L.scalarCoefficient_pairing_mem hinj b π i ⟨x.val, x.property.1⟩ k⟩
  obtain ⟨q, hq⟩ : ∃ q : ι → A, ∀ k, L.Q (v k).val = π ^ i * q k := by
    choose q hq using fun k => (v k).property (v k).val
    exact ⟨q, hq⟩
  let z : ι → (L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A O π) i :=
    fun k => (b k) • ⟨fun l => algebraMap A O ((v k).val l),
      L.receivingLattice_pairing_map_mem hinj π i (v k)⟩
  have hz : (∑ k, (z k).val) = x.val := by
    ext l
    simpa [z, v, scalarCoefficient, Algebra.smul_def, mul_comm] using b.sum_repr (x.val l)
  have hdiag (k : ι) : (L.receivingLattice (E := E) hinj).Q (z k).val =
      algebraMap A O (π ^ i) * (algebraMap A O (q k) • c k) := by
    change (L.receivingLattice (E := E) hinj).Q
      (b k • (fun l => algebraMap A O ((v k).val l))) = _
    rw [QuadraticMap.map_smul, L.receivingLattice_Q_map, hq, map_mul, hc]
    simp [smul_eq_mul, pow_two]
    ring
  have hsum : (2 * algebraMap A O π ^ i) ∣
      ∑ k, (L.receivingLattice (E := E) hinj).Q (z k).val := by
    have hd := (L.receivingLattice (E := E) hinj).pairing_quadratic_sum_congruence
      (algebraMap A O π) i Finset.univ z
    rw [hz] at hd
    convert dvd_sub x.property.2 hd using 1
    ring
  obtain ⟨a, ha⟩ := hsum
  have heq : ∑ k, (q k) • c k = (2 : O) * a := by
    apply mul_left_cancel₀ (show algebraMap A O (π ^ i) ≠ 0 from
      fun h => pow_ne_zero i hπ (hinj (h.trans (map_zero _).symm)))
    calc
      algebraMap A O (π ^ i) * (∑ k, (q k) • c k) =
          ∑ k, (L.receivingLattice (E := E) hinj).Q (z k).val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simpa [Algebra.smul_def] using (hdiag k).symm
      _ = (2 * algebraMap A O π ^ i) * a := ha
      _ = algebraMap A O (π ^ i) * (2 * a) := by rw [map_pow]; ring
  have hcoeff : q j = 2 * c.repr a j := by
    have he := congrArg (fun w : O => c.repr w j) heq
    have hr : (c.repr (∑ k, q k • c k)) j = q j := by
      simp [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, eq_comm]
    rw [hr] at he
    have htwo : (2 : O) * a = (2 : A) • a := by simp [Algebra.smul_def, map_ofNat]
    simpa [htwo, map_smul, smul_eq_mul] using he
  refine ⟨(v j).property, ?_⟩
  use c.repr a j
  change L.Q (v j).val = _
  rw [hq, hcoeff]
  ring

variable [IsDiscreteValuationRing A] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]
    [Finite (ResidueField A)] [CharP (ResidueField A) 2]

/-- Exact B_i′=image(O⊗B_i) follows from the étale squared basis. -/
theorem receivingLattice_norm_range (π : A) (hπ : π ≠ 0) (i : ℕ) :
    LinearMap.range (L.scalarSubmoduleMap (O := O) (L.normLattice π i)) =
      (L.receivingLattice (E := E) hinj).normLattice (algebraMap A O π) i := by
  classical
  letI : Module.IsTorsionFree A O := FlatClosure.torsionFree_of_flat A
  letI : Module.Free A O := inferInstance
  let b := Module.Free.chooseBasis A O
  letI : Fintype (Module.Free.ChooseBasisIndex A O) := Fintype.ofFinite _
  let c := EtaleSquareBasis.squareBasis b
  apply le_antisymm (L.receivingLattice_norm_range_le hinj π i)
  intro x hx
  let v : Module.Free.ChooseBasisIndex A O → L.normLattice π i := fun j =>
    ⟨L.scalarCoefficient b x j, L.scalarCoefficient_norm_mem hinj b c
      (EtaleSquareBasis.squareBasis_apply b) π hπ i ⟨x, hx⟩ j⟩
  refine ⟨∑ j, b j ⊗ₜ[A] v j, ?_⟩
  ext k
  simp only [map_sum, scalarSubmoduleMap_tmul, Finset.sum_apply, v, scalarCoefficient]
  simpa [Algebra.smul_def] using b.sum_repr (x k)
end LocalDensityMass.BasedLattice
