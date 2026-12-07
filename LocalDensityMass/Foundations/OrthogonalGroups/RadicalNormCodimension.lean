import LocalDensityMass.Invariants.RadicalNormIndex
import LocalDensityMass.Invariants.LowNormParity

/-! The μ_i and the codimension of the image of B_i in A_i/X_i. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "ν" => L.canonicalNormExponent π D.uniformizer_irreducible
local notation "ω" => L.canonicalWeightExponent π D.uniformizer_irreducible
local notation "ν'" => L.radicalNormExponent π D.uniformizer_irreducible
local notation "ω'" => L.radicalWeightExponent π D.uniformizer_irreducible

/-- The manuscript μ_i, given by the λ_i and the two primed ceilings. -/
def normImageDefect (i : ℕ) : ℕ :=
  (L.normCongruenceIndex D i).toNat -
    (((e + i) - ν' i) + 1) / 2 - (((e + i) - ω' i) + 1) / 2

/-- The two individual ceiling drops are at most one. -/
theorem normImageDefect_le_two (i : ℕ) : L.normImageDefect D i ≤ 2 := by
  have hn₀ := L.canonicalNormExponent_le_radical π D.uniformizer_irreducible i
  have hn₂ := L.radicalNormExponent_upper_bound π D.uniformizer_irreducible i
  have hw₀ := L.canonicalWeightExponent_le_radical π D.uniformizer_irreducible i
  have hw₂ := L.radicalWeightExponent_upper_bound π D.uniformizer_irreducible i
  unfold normImageDefect
  rw [L.normCongruenceIndex_eq_formula D i]
  omega

/-- Both ceiling drops force the vertex condition when μ_i is two. -/
theorem normImageDefect_eq_two_vertexCondition (i : ℕ)
    (hμ : L.normImageDefect D i = 2) : L.VertexCondition D i := by
  have hocc : i ∈ L.jordanScales D := by
    by_contra hm
    unfold normImageDefect at hμ
    rw [L.normCongruenceIndex_eq_formula D i,
      L.radicalNormExponent_eq_of_missing D i hm,
      L.radicalWeightExponent_eq_of_missing D i hm] at hμ
    omega
  have hn₀ := L.canonicalNormExponent_le_radical π D.uniformizer_irreducible i
  have hn₂ := L.radicalNormExponent_upper_bound π D.uniformizer_irreducible i
  have hw₀ := L.canonicalWeightExponent_le_radical π D.uniformizer_irreducible i
  have hw₂ := L.radicalWeightExponent_upper_bound π D.uniformizer_irreducible i
  unfold normImageDefect at hμ
  rw [L.normCongruenceIndex_eq_formula D i] at hμ
  have hn : ν i < e + i := by omega
  by_contra hv
  have hw := L.lowNorm_noVertex_weightExponent_eq D i hv hocc hn
  omega

local instance radicalNormCodimensionPairingModule (i : ℕ) : Module κ (L.PairingNondegenerateQuotient π i) :=
  L.pairingNondegenerateModule π i D.reduction D.reduction_kernel D.reduction_surjective
local instance radicalNormCodimensionImageModule (i : ℕ) : Module κ (L.NormImageQuotient D i) := L.normImageQuotientModule D i

/-- Quotienting the residue pairing space by W has the indicated length. -/
theorem normSupRadical_quotient_length_eq_codim (i : ℕ) :
    Module.length A ((L.pairingLattice π i) ⧸
      (L.normLatticeIn D i ⊔ L.pairingRadicalIn D i)) =
      (Module.finrank κ (L.PairingNondegenerateQuotient π i ⧸ L.normImage D i) : ℕ∞) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let W := L.normImage D i
  let X := L.pairingRadicalIn D i
  let B := L.normLatticeIn D i
  let E := L.PairingNondegenerateQuotient π i
  let Z := E ⧸ W
  letI : IsScalarTower A κ E :=
    ResidueScalars.module_isScalarTower D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel X
        (fun x => L.pairingRadicalLattice_smul_mem π i x))
  let f : L.pairingLattice π i →ₗ[A] Z := (W.mkQ.restrictScalars A).comp X.mkQ
  have hz (x : L.pairingLattice π i) :
      X.mkQ x ∈ W ↔ ∃ b : L.normLattice π i, X.mkQ ⟨b.val, b.property.1⟩ = X.mkQ x := by
    change X.mkQ x ∈ LinearMap.range (L.normImageInclusion D i) ↔ _
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) z
      exact ⟨b, hz⟩
    · rintro ⟨b, hb⟩
      exact ⟨Submodule.Quotient.mk b, hb⟩
  have hf : Function.Surjective f :=
    W.mkQ_surjective.comp X.mkQ_surjective
  have hk : f.ker = B ⊔ X := by
    ext x
    rw [LinearMap.mem_ker]
    change W.mkQ (X.mkQ x) = 0 ↔ x ∈ B ⊔ X
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hz]
    constructor
    · rintro ⟨b, hb⟩
      let y : L.pairingLattice π i := ⟨b.val, b.property.1⟩
      have hy : y ∈ B := b.property
      have hx : x - y ∈ X := by
        apply (Submodule.Quotient.mk_eq_zero X).mp
        change X.mkQ (x - y) = 0
        rw [map_sub, show X.mkQ y = X.mkQ x from hb, sub_self]
      exact Submodule.mem_sup.mpr ⟨y, hy, x - y, hx, by abel⟩
    · intro hx
      obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      have hnorm : b.val ∈ L.normLattice π i := hb
      refine ⟨⟨b.val, hnorm⟩, ?_⟩
      change X.mkQ b = X.mkQ (b + y)
      rw [map_add, show X.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero X).mpr hy, add_zero]
  have hlen := ((Submodule.quotEquivOfEq (B ⊔ X) f.ker hk.symm).trans
    (f.quotKerEquivOfSurjective hf)).length_eq
  letI : FiniteDimensional κ E := L.pairingNondegenerate_finiteDimensional i D
  change Module.length A ((L.pairingLattice π i) ⧸ (B ⊔ X)) = _
  rw [hlen, Module.length_eq_of_surjective (R := κ) (S := A) (M := Z) D.reduction_surjective,
    Module.length_eq_finrank κ Z]

/-- The computed norm-index loss is exactly the codimension of W. -/
theorem normImageDefect_eq_codim (i : ℕ) :
    L.normImageDefect D i =
      Module.finrank κ (L.PairingNondegenerateQuotient π i ⧸ L.normImage D i) := by
  have h := L.normCongruenceIndex_eq_radical_length_add D i
  rw [L.radicalNormCongruenceQuotient_length_eq_formula D i,
    L.normSupRadical_quotient_length_eq_codim D i, ← Nat.cast_add] at h
  unfold normImageDefect
  rw [h, ENat.toNat_natCast]
  omega

theorem normImageDefect_le_rank (i : ℕ) :
    L.normImageDefect D i ≤ min 2 (L.jordanRank D i) := by
  rw [le_min_iff]
  refine ⟨L.normImageDefect_le_two D i, ?_⟩
  letI := L.pairingNondegenerate_finiteDimensional i D
  have h := (L.normImage D i).finrank_quotient_add_finrank
  rw [← L.normImageDefect_eq_codim D i, L.canonicalPairingQuotient_finrank i D] at h
  omega

end LocalDensityMass.BasedLattice
