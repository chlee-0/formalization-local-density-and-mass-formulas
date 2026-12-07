import LocalDensityMass.Lattice.NormLatticeAdaptedBasisExists
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalNormCodimension
import LocalDensityMass.Foundations.OrthogonalGroups.IntrinsicRadical
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The norm image and pairing matrix in the one-head case of Proposition 7.3. -/

noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F (n + 1)) (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "e" => D.ramificationIndex
local instance oneHeadTailPairingModule : Module κ (L.PairingNondegenerateQuotient π 0) :=
  L.pairingNondegenerateModule π 0 D.reduction D.reduction_kernel D.reduction_surjective

/-- In the one-head case the last adapted vectors belong to the norm lattice.
Their classes give its image basis and their pairing matrix is the
reduction of the trailing Gram. This includes an empty tail. -/
theorem normImage_exists_basis_oneHead_tail_toMatrix
    (hM : L.IsModular π 0)
    (v : Module.Basis (Fin (n + 1)) A ↥(L.pairingLattice π 0))
    (hv : L.IsNormAdaptedBasis D 0 v)
    (hord : ∀ a b : Fin (n + 1), a.val = 0 → b.val = 1 →
      (min (DVR.idealExponent π hπ (Ideal.span {L.Q (v a : Fin (n + 1) → A)}))
        ((e + 0 : ℕ) : ℕ∞)).toNat ≤
      (min (DVR.idealExponent π hπ (Ideal.span {L.Q (v b : Fin (n + 1) → A)}))
        ((e + 0 : ℕ) : ℕ∞)).toNat)
    (hν : L.canonicalNormExponent π hπ 0 < e)
    (hω : L.canonicalWeightExponent π hπ 0 = e) :
    (∀ a : Fin n, (v a.succ : Fin (n + 1) → A) ∈ L.normLattice π 0) ∧
    ∃ basis : Module.Basis (Fin n) κ (L.NormImage D 0),
      (∀ a, (basis a : L.PairingNondegenerateQuotient π 0) =
        (L.pairingRadicalIn D 0).mkQ (v a.succ)) ∧
      LinearMap.BilinForm.toMatrix basis (L.normImagePairing D 0) =
        (Matrix.submatrix (fun a b : Fin (n + 1) => L.h (v a) (v b))
          Fin.succ Fin.succ).map D.reduction := by
  haveI := L.pairingNondegenerate_finiteDimensional 0 D
  let W := L.normImage D 0
  let X := L.pairingRadicalIn D 0
  let depth (a : Fin (n + 1)) :=
    (min (DVR.idealExponent π hπ (Ideal.span {L.Q (v a : Fin (n + 1) → A)}))
      (e : ℕ∞)).toNat
  let scale (a : Fin (n + 1)) := if a.val < 2 then π ^ ((e - depth a + 1) / 2) else 1
  have hspan : L.normLattice π 0 = Submodule.span A (Set.range
      (fun a : Fin (n + 1) => scale a • (v a : Fin (n + 1) → A))) := by
    simpa only [scale, depth, Nat.add_zero] using L.normLattice_eq_of_adapted D 0 v hv
  obtain ⟨h0, h1⟩ := L.adapted_head_eq_canonical D 0 v hv hord
  have hdepth0 : depth 0 = L.canonicalNormExponent π hπ 0 := by
    rw [show (0 : Fin (n + 1)) = ⟨0, L.rank_pos⟩ from Fin.ext (by simp)]
    simpa only [depth, Nat.add_zero, min_eq_left hν.le] using h0
  have hscale0 : D.reduction (scale 0) = 0 := by
    have hp : (e - depth 0 + 1) / 2 ≠ 0 := by rw [hdepth0]; omega
    have hπzero : D.reduction π = 0 := by
      change π ∈ RingHom.ker D.reduction
      rw [D.reduction_kernel]
      exact Ideal.mem_span_singleton_self π
    rw [show scale 0 = π ^ ((e - depth 0 + 1) / 2) from if_pos (by simp),
      map_pow, hπzero, zero_pow hp]
  have htailScale (a : Fin n) : scale a.succ = 1 := by
    by_cases ha : a.succ.val < 2
    · have ha1 : a.succ.val = 1 := by simp only [Fin.val_succ] at ha ⊢; omega
      have hd : depth a.succ = e := by
        simpa only [depth, Nat.add_zero, hω, min_self] using h1 a.succ ha1
      simp only [scale, if_pos ha, hd, Nat.sub_self, zero_add,
        show (1 : ℕ) / 2 = 0 by decide, pow_zero]
    · exact if_neg ha
  have htail (a : Fin n) : (v a.succ : Fin (n + 1) → A) ∈ L.normLattice π 0 := by
    rw [hspan]
    apply Submodule.subset_span
    refine ⟨a.succ, ?_⟩
    change scale a.succ • (v a.succ : Fin (n + 1) → A) = v a.succ
    rw [htailScale, one_smul]
  let w : Fin n → ↥W := fun a =>
    ⟨X.mkQ (v a.succ), ⟨Submodule.Quotient.mk ⟨(v a.succ).val, htail a⟩, rfl⟩⟩
  let T := (Submodule.span κ (Set.range w)).map W.subtype
  have hpairing : L.pairingLattice π 0 = ⊤ := by ext x; simp [pairingLattice]
  let J := (LinearEquiv.ofTop (L.pairingLattice π 0) hpairing).symm
  let f : (Fin (n + 1) → A) →ₗ[A] L.PairingNondegenerateQuotient π 0 :=
    X.mkQ.comp J.toLinearMap
  have hf (a : A) (x : Fin (n + 1) → A) : f (a • x) = D.reduction a • f x := by
    rw [map_smul]
    exact (ResidueScalars.module_map_smul D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel X
        (fun z => L.pairingPiMultiple_le_X π 0 ⟨z, rfl⟩)) a _).symm
  have hmem (x : Fin (n + 1) → A) (hx : x ∈ L.normLattice π 0) : f x ∈ T := by
    rw [hspan] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hf]
      induction a using Fin.cases with
      | zero =>
        rw [hscale0, zero_smul]
        exact T.zero_mem
      | succ b =>
        rw [htailScale, map_one, one_smul]
        exact ⟨w b, Submodule.subset_span ⟨b, rfl⟩, rfl⟩
    | zero => simpa only [map_zero] using T.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | smul a x _ hx => rw [hf]; exact T.smul_mem _ hx
  have hW : (⊤ : Submodule κ ↥W) ≤ Submodule.span κ (Set.range w) := by
    apply (Submodule.map_le_map_iff_of_injective W.injective_subtype _ _).mp
    rw [Submodule.map_subtype_top]
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D 0) x
    exact hmem x.val x.property
  have hμ : L.normImageDefect D 0 = 1 := by
    unfold normImageDefect
    rw [L.normCongruenceIndex_eq_formula D 0, L.unimodular_radicalNormExponent D hM,
      L.unimodular_radicalWeightExponent D hM, hω]
    simp only [Nat.add_zero]
    omega
  have hdim : Fintype.card (Fin n) = Module.finrank κ ↥W := by
    have h := W.finrank_quotient_add_finrank
    change Module.finrank κ (L.PairingNondegenerateQuotient π 0 ⧸ L.normImage D 0) +
      Module.finrank κ ↥W = _ at h
    rw [← L.normImageDefect_eq_codim D 0, hμ, L.canonicalPairingQuotient_finrank 0 D,
      hM.jordanRank L D] at h
    rw [Fintype.card_fin]
    omega
  let b := basisOfTopLeSpanOfCardEqFinrank w hW hdim
  have hb (a : Fin n) : b a = w a := by simp [b]
  refine ⟨htail, b, fun a => congrArg Subtype.val (hb a), ?_⟩
  ext a c
  rw [LinearMap.BilinForm.toMatrix_apply, hb, hb]
  change D.reduction (L.integralPairingValue π 0 (v a.succ) (v c.succ)) =
    D.reduction (L.h (v a.succ) (v c.succ))
  congr 1
  simpa only [pow_zero, one_mul] using L.integralPairingValue_spec π 0 (v a.succ) (v c.succ)

end LocalDensityMass.BasedLattice
