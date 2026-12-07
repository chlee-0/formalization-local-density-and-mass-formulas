import LocalDensityMass.Invariants.NormCongruenceHeads
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalNormCodimension
import Mathlib.RingTheory.Nakayama

/-! The image of the pairing radical in A_i/B_i when μ_i=2.
This uses the ordinary A-module with its norm-lattice kernel. -/
noncomputable section
open scoped Pointwise
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer

/-- At codimension two the X_i image in C is precisely πC. -/
theorem normCongruence_radicalImage_eq_uniformizerRange (i : ℕ)
    (hμ : L.normImageDefect D i = 2) :
    (L.pairingRadicalIn D i).map (L.normLatticeIn D i).mkQ =
      LinearMap.range (π • LinearMap.id (R := A) (M := L.NormCongruenceQuotient D i)) := by
  let B := L.normLatticeIn D i
  let X := L.pairingRadicalIn D i
  let C := L.NormCongruenceQuotient D i
  let P : Submodule A C := LinearMap.range (π • LinearMap.id)
  let H : Submodule A C := X.map B.mkQ
  let Z := C ⧸ P
  have hP : P ≤ H := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective B z
    exact ⟨π • a, L.pairingRadicalLattice_smul_mem π i a, by rw [map_smul]; rfl⟩
  have hH : Module.length A (C ⧸ H) = 2 := by
    rw [(Submodule.quotientQuotientEquivQuotientSup B X).length_eq,
      L.normSupRadical_quotient_length_eq_codim D i, ← L.normImageDefect_eq_codim D i, hμ]
    norm_num
  let annihilate := ResidueScalars.quotient_kernel_annihilates D.reduction π
    D.reduction_kernel P (fun x => ⟨x, rfl⟩)
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Module κ Z := ResidueScalars.module D.reduction D.reduction_surjective annihilate
  letI : IsScalarTower A κ Z :=
    ResidueScalars.module_isScalarTower D.reduction D.reduction_surjective annihilate
  letI := L.normCongruenceQuotient_finite D i
  letI : Finite Z := Finite.of_surjective P.mkQ P.mkQ_surjective
  letI : FiniteDimensional κ Z := Module.Finite.of_finite
  obtain ⟨v, hv⟩ := L.normCongruenceQuotient_exists_spanning_heads D i
  let u : {j : Fin n // j.val < 2} → Z := fun j => P.mkQ (B.mkQ (v j.val))
  let S := Submodule.span κ (Set.range u)
  have hu : S = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨x, rfl⟩ := P.mkQ_surjective z
    have hx : x ∈ Submodule.span A (Set.range (fun j : {j : Fin n // j.val < 2} =>
        B.mkQ (v j.val))) := by
      rw [hv]
      trivial
    change P.mkQ x ∈ S
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add]
      exact S.add_mem hy hz
    | smul a y _ hy =>
      rw [map_smul, ← IsScalarTower.algebraMap_smul κ a (P.mkQ y)]
      exact S.smul_mem _ hy
  have hcard : Fintype.card {j : Fin n // j.val < 2} ≤ 2 := by
    let f : {j : Fin n // j.val < 2} → Fin 2 := fun j => ⟨j.val.val, j.property⟩
    have hf : Function.Injective f := by
      intro j k h
      have hval : j.val.val = k.val.val := congrArg (fun a : Fin 2 => a.val) h
      exact Subtype.ext (Fin.ext hval)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hdim : Module.finrank κ Z ≤ 2 :=
    (finrank_le_of_span_eq_top hu).trans hcard
  have hlen : Module.length A Z ≤ 2 := by
    rw [Module.length_eq_of_surjective (R := κ) (S := A) (M := Z) D.reduction_surjective,
      Module.length_eq_finrank κ Z]
    exact_mod_cast hdim
  have hsplit := TauCeti.length_quotient_eq_length_map_add_length_quotient_sup H P
  rw [sup_eq_right.mpr hP, hH] at hsplit
  have hle : Module.length A (H.map P.mkQ) + (2 : ℕ∞) ≤ 0 + 2 := by
    rw [← hsplit, zero_add]
    exact hlen
  have hz : Module.length A (H.map P.mkQ) = 0 :=
    le_antisymm ((ENat.add_le_add_iff_right (k := 2) (by simp)).mp hle) zero_le
  letI : Subsingleton (H.map P.mkQ) := Module.length_eq_zero_iff.mp hz
  apply le_antisymm ?_ hP
  intro x hx
  have hx0 : (⟨P.mkQ x, ⟨x, hx, rfl⟩⟩ : ↥(H.map P.mkQ)) = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero P).mp (congrArg Subtype.val hx0)

/-- The quotient and W come from a summand J whose complement T lies in X_i.
The grouped Jordan summand supplies these two submodule conditions. -/
theorem normCongruence_summand_and_normImage_of_defect_two (i : ℕ)
    (hμ : L.normImageDefect D i = 2)
    (J T : Submodule A ↥(L.pairingLattice π i)) (hJT : J ⊔ T = ⊤)
    (hTX : T ≤ L.pairingRadicalIn D i) :
    J.map (L.normLatticeIn D i).mkQ = ⊤ ∧
      ((L.normLatticeIn D i) ⊓ J).map (L.pairingRadicalIn D i).mkQ =
        (L.normLatticeIn D i).map (L.pairingRadicalIn D i).mkQ := by
  let B := L.normLatticeIn D i
  let X := L.pairingRadicalIn D i
  let C := L.NormCongruenceQuotient D i
  let P : Submodule A C := LinearMap.range (π • LinearMap.id)
  let J' := J.map B.mkQ
  let T' := T.map B.mkQ
  have hP : X.map B.mkQ = P := L.normCongruence_radicalImage_eq_uniformizerRange D i hμ
  have hT : T' ≤ P := by
    rw [← hP]
    exact Submodule.map_mono hTX
  have htop : J' ⊔ T' = ⊤ := by
    change J.map B.mkQ ⊔ T.map B.mkQ = ⊤
    rw [← Submodule.map_sup, hJT, Submodule.map_top, LinearMap.range_eq_top.mpr B.mkQ_surjective]
  have hπP : (Ideal.span {π} : Ideal A) • (⊤ : Submodule A C) = P := by
    rw [Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def, Submodule.map_top]
    rfl
  have hJ : J' = ⊤ := by
    letI := L.normCongruenceQuotient_finite D i
    letI : Module.Finite A C := Module.Finite.of_finite
    apply top_unique
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {π})
      (Module.finite_def.mp (inferInstance : Module.Finite A C))
    · rw [← D.uniformizer_irreducible.maximalIdeal_eq]
      exact IsLocalRing.maximalIdeal_le_jacobson ⊥
    · rw [hπP, ← htop]
      exact sup_le_sup le_rfl hT
  refine ⟨hJ, le_antisymm (Submodule.map_mono inf_le_left) ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hbJT : b ∈ J ⊔ T := by rw [hJT]; trivial
  obtain ⟨j, hj, t, ht, hbjt⟩ := Submodule.mem_sup.mp hbJT
  have htP : B.mkQ t ∈ P := hT ⟨t, ht, rfl⟩
  obtain ⟨z, hz⟩ := htP
  have hzJ : z ∈ J' := by rw [hJ]; trivial
  obtain ⟨j', hj', rfl⟩ := hzJ
  have hqt : B.mkQ t = π • B.mkQ j' := hz.symm
  have hjB : j + π • j' ∈ B := by
    apply (Submodule.Quotient.mk_eq_zero B).mp
    change B.mkQ (j + π • j') = 0
    rw [map_add, map_smul, ← hqt, ← map_add, hbjt]
    exact (Submodule.Quotient.mk_eq_zero B).mpr hb
  have hπX : π • j' ∈ X := L.pairingRadicalLattice_smul_mem π i j'
  have htX : t ∈ X := hTX ht
  refine ⟨j + π • j', ⟨hjB, J.add_mem hj (J.smul_mem π hj')⟩, ?_⟩
  rw [← hbjt, map_add, map_add,
    show X.mkQ (π • j') = 0 from (Submodule.Quotient.mk_eq_zero X).mpr hπX,
    show X.mkQ t = 0 from (Submodule.Quotient.mk_eq_zero X).mpr htX]

end LocalDensityMass.BasedLattice
