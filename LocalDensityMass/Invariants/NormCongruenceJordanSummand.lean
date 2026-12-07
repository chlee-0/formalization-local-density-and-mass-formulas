import LocalDensityMass.Invariants.NormCongruenceRadicalImage
import LocalDensityMass.Geometry.Residual.ConstituentResidual

/-! Recover the norm group and image W from the scale-i Jordan block
in the μ_i=2 branch of Proposition 7.3, before normalization. -/
noncomputable section
namespace LocalDensityMass.BasedLattice.JordanAssembly

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ} {L : BasedLattice A F n}
variable (D : DyadicBase A κ) (J : L.JordanAssembly D.uniformizer) (j : J.index)
local notation "π" => D.uniformizer
local notation "i" => J.scale j
local notation "e" => J.blockPairingEmbedding D.uniformizer_irreducible.ne_zero j

/-- The block maps onto the norm-congruence quotient. Its
norm-congruent vectors generate the ambient image in A_i/X_i. -/
theorem block_normCongruence_and_normImage_of_defect_two
    (hμ : L.normImageDefect D i = 2) :
    Function.Surjective ((L.normLatticeIn D i).mkQ.comp e) ∧
      ((L.normLatticeIn D i) ⊓ LinearMap.range e).map (L.pairingRadicalIn D i).mkQ =
        (L.normLatticeIn D i).map (L.pairingRadicalIn D i).mkQ := by
  let proj : ↥(L.pairingLattice π i) →ₗ[A] (Fin (J.rank j) → A) :=
    { toFun := fun x => (J.decomposition.assembly.symm x.val) j
      map_add' := fun x y => by
        change (J.decomposition.assembly.symm (x.val + y.val)) j = _
        rw [map_add]
        rfl
      map_smul' := fun a x => by
        change (J.decomposition.assembly.symm (a • x.val)) j = _
        rw [map_smul]
        rfl }
  let tail : ↥(L.pairingLattice π i) →ₗ[A] ↥(L.pairingLattice π i) := LinearMap.id - LinearMap.comp e proj
  have htop : LinearMap.range e ⊔ LinearMap.range tail = ⊤ := by
    apply top_unique
    intro x _
    apply Submodule.mem_sup.mpr
    exact ⟨e (proj x), ⟨proj x, rfl⟩, tail x, ⟨x, rfl⟩, by
      change e (proj x) + (x - e (proj x)) = x
      abel⟩
  have htail : LinearMap.range tail ≤ L.pairingRadicalIn D i := by
    rintro _ ⟨x, rfl⟩
    exact J.block_remainder_mem_X D.uniformizer_irreducible.ne_zero j D.reduction D.reduction_kernel x
  obtain ⟨ha, hb⟩ := L.normCongruence_summand_and_normImage_of_defect_two D i hμ
    (LinearMap.range e) (LinearMap.range tail) htop htail
  rw [← LinearMap.range_comp] at ha
  exact ⟨LinearMap.range_eq_top.mp ha, hb⟩

/-- The ambient and block norm groups already agree at scale i, before
dividing the form by π^i. -/
theorem block_normGroup_eq_of_defect_two (hμ : L.normImageDefect D i = 2) :
    L.normGroup (J.decomposition.blockRange j) = L.normGroup (L.pairingLattice π i) := by
  let I : Ideal A := Ideal.span {2 * π^i}
  let S := J.decomposition.blockRange j
  have hS : S ≤ L.pairingLattice π i := by
    rintro _ ⟨x, rfl⟩
    exact J.block_pairing_mem D.uniformizer_irreducible.ne_zero j x
  have hscale : L.scaleIdeal S = Ideal.span {π^i} := by
    rw [J.decomposition.scaleIdeal_blockRange, (J.modular j).scaleIdeal_eq D.uniformizer_irreducible.ne_zero]
  have hI : I ≤ L.normGroupCore S := by
    rw [show I = Ideal.span {2 * π^i} from rfl, ← Ideal.span_singleton_mul_span_singleton, ← hscale]
    exact L.normGroupCore_contains_two_scale S
  refine le_antisymm (L.normGroup_mono hS) ?_
  intro b hb
  have hb' : Ideal.Quotient.mk I b ∈ (L.normResidue D i).range := by
    rw [L.normResidue_range D i]
    exact ⟨b, hb, rfl⟩
  obtain ⟨x, hx⟩ := hb'
  obtain ⟨u, hu⟩ := (J.block_normCongruence_and_normImage_of_defect_two D j hμ).1
    ((L.normLatticeIn D i).mkQ x)
  have hQ := congrArg (fun z => ((L.normCongruenceEquiv D i z) : A ⧸ I)) hu
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, L.normCongruenceEquiv_mk,
    L.normResidue_apply] at hQ
  have hd : b - L.Q (J.decomposition.embedding j u) ∈ I := by
    rw [← Ideal.Quotient.eq]
    exact hx.symm.trans hQ.symm
  have hc : L.Q (J.decomposition.embedding j u) ∈ L.normGroup S :=
    ⟨⟨_, ⟨u,rfl⟩⟩, 0, by simp, by simp⟩
  exact sub_add_cancel b _ ▸ (L.normGroup S).add_mem (L.normGroupCore_le_normGroup S (hI hd)) hc

private theorem defect_two_exponent_bounds (hμ : L.normImageDefect D i = 2) :
    L.canonicalNormExponent π D.uniformizer_irreducible i <
      L.radicalNormExponent π D.uniformizer_irreducible i ∧
    L.canonicalWeightExponent π D.uniformizer_irreducible i <
      D.ramificationIndex + i := by
  have hn₀ := L.canonicalNormExponent_le_radical π D.uniformizer_irreducible i
  have hn₂ := L.radicalNormExponent_upper_bound π D.uniformizer_irreducible i
  have hw₀ := L.canonicalWeightExponent_le_radical π D.uniformizer_irreducible i
  have hw₂ := L.radicalWeightExponent_upper_bound π D.uniformizer_irreducible i
  unfold normImageDefect at hμ
  rw [L.normCongruenceIndex_eq_formula D i] at hμ
  exact ⟨by omega, by omega⟩

/-- The normalized constituent carries the exact two exponent shifts. -/
theorem normalizedBlock_exponent_add_of_defect_two (hμ : L.normImageDefect D i = 2) :
    i + (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).canonicalNormExponent
      π D.uniformizer_irreducible 0 = L.canonicalNormExponent π D.uniformizer_irreducible i ∧
    i + (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).canonicalWeightExponent
      π D.uniformizer_irreducible 0 = L.canonicalWeightExponent π D.uniformizer_irreducible i := by
  let S := J.decomposition.blockRange j
  let M := J.normalizedBlock D.uniformizer_irreducible.ne_zero j
  let i₀ := J.scale j
  have hg := J.block_normGroup_eq_of_defect_two D j hμ
  have hcore : L.normGroupCore S = L.normGroupCore (L.pairingLattice π i₀) := by
    ext a
    change (∀ b : A, b*a ∈ L.normGroup S) ↔ (∀ b : A, b*a ∈ L.normGroup (L.pairingLattice π i₀))
    rw [hg]
  have hs : L.scaleIdeal S = L.scaleIdeal (L.pairingLattice π i₀) := by
    rw [J.decomposition.scaleIdeal_blockRange,
      (J.modular j).scaleIdeal_eq D.uniformizer_irreducible.ne_zero,
      J.decomposition.occurring_scaleIdeal π D.uniformizer_irreducible.ne_zero J.scale J.modular j]
  have hw : L.weightIdeal S π = L.weightIdeal (L.pairingLattice π i₀) π := by
    unfold weightIdeal
    rw [hs,hcore]
  have hw' := congrArg (DVR.idealExponent π D.uniformizer_irreducible)
    ((J.decomposition.weightIdeal_blockRange j π).symm.trans hw)
  have hzero : M.pairingLattice π 0 = ⊤ := by ext x; simp [pairingLattice]
  have hW := ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).normalized_weightExponent D ⊤
  have hmw := M.canonicalWeightExponent_spec π D.uniformizer_irreducible 0
  rw [hzero] at hmw
  change (J.decomposition.block j).weightExponent ⊤ π D.uniformizer_irreducible =
    L.weightExponent (L.pairingLattice π i₀) π D.uniformizer_irreducible at hw'
  change (J.decomposition.block j).weightExponent ⊤ π D.uniformizer_irreducible =
    (i₀ : ℕ∞) + M.weightExponent ⊤ π D.uniformizer_irreducible at hW
  rw [← hmw, hw', ← L.canonicalWeightExponent_spec] at hW
  exact ⟨J.normalizedConstituent_normExponent_add D j (defect_two_exponent_bounds D J j hμ).1,
    by exact_mod_cast hW.symm⟩

/-- Two ceiling drops force the normalized block into the strict low-weight case. -/
theorem normalizedBlock_lowWeight_of_defect_two (hμ : L.normImageDefect D i = 2) :
    let M := J.normalizedBlock D.uniformizer_irreducible.ne_zero j
    let ν := M.canonicalNormExponent π D.uniformizer_irreducible 0
    let ω := M.canonicalWeightExponent π D.uniformizer_irreducible 0
    ν < ω ∧ ω < D.ramificationIndex ∧ (ν + ω) % 2 = 1 := by
  dsimp only
  have hs := J.normalizedBlock_exponent_add_of_defect_two D j hμ
  have hνω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  have hw := (defect_two_exponent_bounds D J j hμ).2
  have hp := (L.canonicalWeight_parity_or_above D i).resolve_left (not_le.mpr hw)
  exact ⟨by omega, by omega, by omega⟩

end LocalDensityMass.BasedLattice.JordanAssembly
