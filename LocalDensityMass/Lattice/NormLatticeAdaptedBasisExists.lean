import LocalDensityMass.Lattice.NormLatticeAdaptedBasis
import LocalDensityMass.Lattice.WeightBasis
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-! Ordered adapted bases of the integral pairing lattice in Lemma 6.1.
The proof uses a bounded measure and the norm and weight ideals to obtain
the specified order of the leading norm valuations. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex

private abbrev normValue (a : A) : ℕ∞ :=
  DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))
private abbrev clippedValue (T : ℕ) (a : A) : ℕ :=
  (min (normValue D a) (T : ℕ∞)).toNat

private theorem clipped_le (T : ℕ) (a : A) : clippedValue D T a ≤ T :=
  ENat.toNat_le_of_le_natCast (min_le_right _ _)

private theorem clipped_cast (T : ℕ) (a : A) :
    (clippedValue D T a : ℕ∞) = min (normValue D a) (T : ℕ∞) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top T) (min_le_right _ _))

private theorem valuation_ge (k : ℕ) (a : A) :
    (k : ℕ∞) ≤ normValue D a ↔ π^k ∣ a := by
  simp only [normValue]
  rw [← DVR.idealExponent_span_pow π D.uniformizer_irreducible k,
    DVR.idealExponent_le_iff, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, Ideal.mem_span_singleton]

private theorem clipped_ge (T k : ℕ) (hk : k ≤ T) (a : A) :
    k ≤ clippedValue D T a ↔ π^k ∣ a := by
  have hcast : (k : ℕ∞) ≤ (T : ℕ∞) := by exact_mod_cast hk
  rw [← ENat.natCast_le_natCast, clipped_cast, le_min_iff]
  simpa only [hcast, and_true] using valuation_ge D k a

private theorem clipped_short (T : ℕ) (a : A) :
    clippedValue D T a < T ↔ normValue D a < (T : ℕ∞) := by
  constructor
  · intro h
    have hc : (clippedValue D T a : ℕ∞) < (T : ℕ∞) := by exact_mod_cast h
    rw [clipped_cast, min_lt_iff] at hc
    exact hc.resolve_right (lt_irrefl _)
  · intro h
    have hc : (clippedValue D T a : ℕ∞) < (T : ℕ∞) := by
      rw [clipped_cast, min_eq_left h.le]
      exact h
    exact_mod_cast hc

private theorem short_value (T : ℕ) (a : A) (h : clippedValue D T a < T) :
    normValue D a = (clippedValue D T a : ℕ∞) := by
  rw [clipped_cast, min_eq_left ((clipped_short D T a).mp h).le]

private theorem value_unit (u : Aˣ) (p : ℕ) :
    normValue D ((u : A)*π^p) = (p : ℕ∞) := by
  simp only [normValue]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, DVR.idealExponent_span_pow]

private theorem short_factor (T : ℕ) (a : A) (h : clippedValue D T a < T) :
    ∃ u : Aˣ, a = (u : A)*π^(clippedValue D T a) := by
  have ha : a ≠ 0 := by
    intro hz
    simp [hz, clippedValue, normValue] at h
  obtain ⟨p, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
    D.uniformizer_irreducible
  have hp : (p : ℕ∞) = (clippedValue D T a : ℕ∞) := by
    rw [← value_unit D u p, ← hu, short_value D T a h]
  have hp' : p = clippedValue D T a := by exact_mod_cast hp
  exact ⟨u, by simpa only [hp'] using hu⟩

private theorem norm_threshold (i : ℕ) (a : A) :
    2*π^i ∣ a ↔ π^(e+i) ∣ a := by
  rw [D.two_eq, mul_assoc, ← pow_add]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(D.twoUnit : A)*w, by rw [hw]; ring⟩
  · rintro ⟨w, hw⟩
    refine ⟨(↑(D.twoUnit⁻¹) : A)*w, ?_⟩
    rw [hw]
    calc
      π^(e+i)*w = ((D.twoUnit : A)*(↑(D.twoUnit⁻¹) : A))*(π^(e+i)*w) := by simp
      _ = ((D.twoUnit : A)*π^(e+i))*((↑(D.twoUnit⁻¹) : A)*w) := by ring

private theorem pairing_finrank (i : ℕ) :
    Module.finrank A (L.pairingLattice π i) = n := by
  let S := L.pairingLattice π i
  let f : (Fin n → A) →ₗ[A] S :=
    { toFun := fun x => ⟨π^i • x, L.pairingLattice_smul_mem π i x⟩
      map_add' := fun x y => Subtype.ext (smul_add _ _ _)
      map_smul' := fun a x => Subtype.ext (smul_comm (π^i) a x) }
  have hf : Function.Injective f := by
    intro x y h
    ext a
    apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
    have hc := congrArg (fun z : S => (z : Fin n → A) a) h
    change π^i * x a = π^i * y a at hc
    exact hc
  have hlo := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hhi := LinearMap.finrank_le_finrank_of_injective (f := S.subtype) Subtype.val_injective
  have hd : Module.finrank A (Fin n → A) = n := Module.finrank_fin_fun A
  rw [hd] at hlo hhi
  exact Nat.le_antisymm hhi hlo

private theorem initial_basis (i : ℕ) :
    Nonempty (Module.Basis (Fin n) A ↥(L.pairingLattice π i)) := by
  exact ⟨(invariantBasis (L.pairingLattice π i)).reindex (finCongr (pairing_finrank L D i))⟩

private theorem ordered_permutation {α : Type*} [LinearOrder α] (f : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (fun a => f (σ a)) := by
  classical
  let tag : Fin n → α ×ₗ Fin n := fun a => toLex (f a, a)
  have hi : Function.Injective tag := by
    intro a b h
    exact congrArg (fun z : α ×ₗ Fin n => (ofLex z).2) h
  let s : Finset (α ×ₗ Fin n) := Finset.univ.image tag
  have hc : s.card = n := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  let emb : Fin n → s := fun a => ⟨tag a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  have he : Function.Bijective emb := by
    constructor
    · intro a b h
      exact hi (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
      exact ⟨a, Subtype.ext ha⟩
  let E : Fin n ≃ s := Equiv.ofBijective emb he
  let O : Fin n ≃o s := s.orderIsoOfFin hc
  let σ : Equiv.Perm (Fin n) := O.toEquiv.trans E.symm
  have htag : ∀ a, tag (σ a) = (O a : α ×ₗ Fin n) := by
    intro a
    exact congrArg Subtype.val (E.apply_symm_apply (O a))
  refine ⟨σ, ?_⟩
  intro a b hab
  have hs : tag (σ a) ≤ tag (σ b) := by
    rw [htag, htag]
    exact O.monotone hab
  exact Prod.Lex.monotone_fst _ _ hs

private theorem norm_sub_congruence (i : ℕ) (x y : L.pairingLattice π i) (μ : A) :
    2*π^i ∣ L.Q ((y : Fin n → A)-μ • (x : Fin n → A)) -
      (L.Q (y : Fin n → A)+μ^2*L.Q (x : Fin n → A)) := by
  let v : Fin 2 → (Fin n → A) := ![(y : Fin n → A), (x : Fin n → A)]
  let c : Fin 2 → A := ![1, -μ]
  have hv : ∀ a, v a ∈ L.pairingLattice π i := by
    intro a
    fin_cases a <;> simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      first | exact y.property | exact x.property
  have h := L.normBasisCongruence D i v hv c
  simpa [v, c, Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using h

private theorem improve_pair (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i)) (a b : Fin n)
    (hab : a ≠ b)
    (hpq : clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
      clippedValue D (e+i) (L.Q (v b : Fin n → A)))
    (hq : clippedValue D (e+i) (L.Q (v b : Fin n → A)) < e+i)
    (hpar : clippedValue D (e+i) (L.Q (v a : Fin n → A)) % 2 =
      clippedValue D (e+i) (L.Q (v b : Fin n → A)) % 2) :
    ∃ w : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      (∀ c, c ≠ b → w c = v c) ∧
      clippedValue D (e+i) (L.Q (v b : Fin n → A)) <
        clippedValue D (e+i) (L.Q (w b : Fin n → A)) := by
  classical
  let p := clippedValue D (e+i) (L.Q (v a : Fin n → A))
  let q := clippedValue D (e+i) (L.Q (v b : Fin n → A))
  obtain ⟨u, hu⟩ := short_factor D (e+i) (L.Q (v a : Fin n → A)) (lt_of_le_of_lt hpq hq)
  obtain ⟨t, ht⟩ := short_factor D (e+i) (L.Q (v b : Fin n → A)) hq
  have hd : p+2*((q-p)/2) = q := by dsimp only [p, q]; omega
  obtain ⟨μ, hμ⟩ := D.square_layer u p ((q-p)/2) (-(t : A))
  have hdiag : π^(q+1) ∣ L.Q (v b : Fin n → A)+μ^2*L.Q (v a : Fin n → A) := by
    rw [hd] at hμ
    have he : π^q * (-(t : A))-((u : A)*π^p)*μ^2 =
        -(L.Q (v b : Fin n → A)+μ^2*L.Q (v a : Fin n → A)) := by
      rw [hu, ht]
      ring
    rw [he] at hμ
    exact dvd_neg.mp (Ideal.mem_span_singleton.mp hμ)
  have hfv : (v.coord b) (-μ • v a) = 0 := by
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hab, Ne.symm hab]
  let E := LinearEquiv.transvection hfv
  let w := v.map E
  have hwb : w b = v b-μ • v a := by
    calc
      w b = v b + (-μ) • v a := by
        simp [w, E, Module.Basis.map_apply, LinearEquiv.transvection.apply,
          LinearMap.transvection.apply, Module.Basis.coord_apply, Module.Basis.repr_self]
      _ = v b-μ • v a := by
        apply Subtype.ext
        funext j
        change (v b : Fin n → A) j + (-μ) * (v a : Fin n → A) j =
          (v b : Fin n → A) j - μ * (v a : Fin n → A) j
        ring
  have hwc : ∀ c, c ≠ b → w c = v c := by
    intro c hc
    simp [w, E, Module.Basis.map_apply, LinearEquiv.transvection.apply, LinearMap.transvection.apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, hc, Ne.symm hc]
  have hnew : π^(q+1) ∣ L.Q (w b : Fin n → A) := by
    have her := (norm_threshold D i _).mp (norm_sub_congruence L D i (v a) (v b) μ)
    have hqe : q+1 ≤ e+i := by dsimp only [q]; omega
    have he : π^(q+1) ∣ L.Q ((v b : Fin n → A)-μ • (v a : Fin n → A)) -
        (L.Q (v b : Fin n → A)+μ^2*L.Q (v a : Fin n → A)) :=
      dvd_trans (pow_dvd_pow π hqe) her
    have hbval : (w b : Fin n → A) = (v b : Fin n → A)-μ • (v a : Fin n → A) := by
      simpa only [Submodule.coe_sub, Submodule.coe_smul] using congrArg Subtype.val hwb
    rw [hbval]
    convert dvd_add hdiag he using 1 <;> ring
  refine ⟨w, hwc, ?_⟩
  have hqe : q+1 ≤ e+i := by dsimp only [q]; omega
  have hl := (clipped_ge D (e+i) (q+1) hqe _).mpr hnew
  change q < clippedValue D (e+i) (L.Q (w b : Fin n → A))
  omega

private abbrev basisScore (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i)) : ℕ :=
  ∑ a, clippedValue D (e+i) (L.Q (v a : Fin n → A))

private theorem score_bound (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i)) : basisScore L D i v ≤ n*(e+i) := by
  calc
    basisScore L D i v ≤ ∑ _a : Fin n, (e+i) := by
      unfold basisScore
      exact Finset.sum_le_sum (fun a _ => clipped_le D (e+i) (L.Q (v a : Fin n → A)))
    _ = n*(e+i) := by simp [Finset.sum_const, smul_eq_mul]

private theorem exists_separated_basis (i : ℕ) :
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      ∀ a b, a ≠ b →
        clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
          clippedValue D (e+i) (L.Q (v b : Fin n → A)) →
        clippedValue D (e+i) (L.Q (v b : Fin n → A)) < e+i →
        clippedValue D (e+i) (L.Q (v a : Fin n → A)) % 2 ≠
          clippedValue D (e+i) (L.Q (v b : Fin n → A)) % 2 := by
  classical
  obtain ⟨v0⟩ := initial_basis L D i
  let scores := (Finset.range (n*(e+i)+1)).filter
    (fun k => ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i), basisScore L D i v = k)
  have hs : scores.Nonempty := by
    refine ⟨basisScore L D i v0, Finset.mem_filter.mpr ⟨?_, v0, rfl⟩⟩
    exact Finset.mem_range.mpr (by have := score_bound L D i v0; omega)
  have hmaxmem := Finset.mem_filter.mp (scores.max'_mem hs)
  obtain ⟨v, hv⟩ := hmaxmem.2
  have hmax : ∀ w : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      basisScore L D i w ≤ basisScore L D i v := by
    intro w
    rw [hv]
    apply scores.le_max'
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := score_bound L D i w; omega), w, rfl⟩
  refine ⟨v, ?_⟩
  intro a b hab hpq hq heq
  obtain ⟨w, hw, hwb⟩ := improve_pair L D i v a b hab hpq hq heq
  have hsum : basisScore L D i v < basisScore L D i w := by
    apply Finset.sum_lt_sum
    · intro c _
      by_cases hc : c = b
      · subst c
        exact hwb.le
      · exact le_of_eq (congrArg
          (fun y : L.pairingLattice π i => clippedValue D (e+i) (L.Q (y : Fin n → A)))
          (hw c hc).symm)
    · exact ⟨b, Finset.mem_univ _, hwb⟩
  exact (not_lt_of_ge (hmax w)) hsum

private theorem exists_sorted_separated (i : ℕ) :
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      Monotone (fun a => normValue D (L.Q (v a : Fin n → A))) ∧
      ∀ a b, a ≠ b →
        clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
          clippedValue D (e+i) (L.Q (v b : Fin n → A)) →
        clippedValue D (e+i) (L.Q (v b : Fin n → A)) < e+i →
        clippedValue D (e+i) (L.Q (v a : Fin n → A)) % 2 ≠
          clippedValue D (e+i) (L.Q (v b : Fin n → A)) % 2 := by
  classical
  obtain ⟨v, hv⟩ := exists_separated_basis L D i
  obtain ⟨σ, hσ⟩ := ordered_permutation (fun a => normValue D (L.Q (v a : Fin n → A)))
  refine ⟨v.reindex σ.symm, ?_, ?_⟩
  · simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using hσ
  · intro a b hab hpq hq
    simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using
      hv (σ a) (σ b) (fun h => hab (σ.injective h))
        (by simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using hpq)
        (by simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using hq)

private theorem exists_normAdaptedBasis_ordered (i : ℕ) :
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      L.IsNormAdaptedBasis D i v ∧
      Monotone (fun a => normValue D (L.Q (v a : Fin n → A))) ∧
      ∀ a b : Fin n, a.val = 0 → b.val = 1 →
        (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat ≤
          (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat := by
  classical
  obtain ⟨v, hfull, hs⟩ := exists_sorted_separated L D i
  have hm : Monotone (fun a => clippedValue D (e+i) (L.Q (v a : Fin n → A))) := by
    intro a b hab
    rw [← ENat.natCast_le_natCast, clipped_cast, clipped_cast]
    exact min_le_min (hfull hab) le_rfl
  have htail : ∀ a : Fin n, 2 ≤ a.val → 2*π^i ∣ L.Q (v a : Fin n → A) := by
    intro a ha
    apply (norm_threshold D i _).mpr
    apply (clipped_ge D (e+i) (e+i) le_rfl _).mp
    have hle := clipped_le D (e+i) (L.Q (v a : Fin n → A))
    by_contra hnot
    have hshort : clippedValue D (e+i) (L.Q (v a : Fin n → A)) < e+i := by omega
    let z : Fin n := ⟨0, L.rank_pos⟩
    let o : Fin n := ⟨1, by omega⟩
    have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; dsimp [z, o] at this; omega
    have hza : z ≠ a := by intro h; have := congrArg Fin.val h; dsimp [z] at this; omega
    have hoa : o ≠ a := by intro h; have := congrArg Fin.val h; dsimp [o] at this; omega
    have hzle : z ≤ o := by change z.val ≤ o.val; simp [z, o]
    have hoale : o ≤ a := by change o.val ≤ a.val; dsimp [o]; omega
    have hzale : z ≤ a := le_trans hzle hoale
    have hoshort := lt_of_le_of_lt (hm hoale) hshort
    have h01 := hs z o hzo (hm hzle) hoshort
    have h0a := hs z a hza (hm hzale) hshort
    have h1a := hs o a hoa (hm hoale) hshort
    omega
  have hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
        clippedValue D (e+i) (L.Q (v b : Fin n → A)) := by
    intro a b ha hb
    exact hm (show a ≤ b by change a.val ≤ b.val; omega)
  refine ⟨v, ⟨htail, ?_, ?_, ?_⟩, hfull, hord⟩
  · intro a b ha hb hqa hqb
    have hca := (clipped_short D (e+i) _).mpr hqa
    have hcb := (clipped_short D (e+i) _).mpr hqb
    change normValue D (L.Q (v a : Fin n → A)) ≤ normValue D (L.Q (v b : Fin n → A))
    rw [short_value D _ _ hca, short_value D _ _ hcb]
    exact_mod_cast hord a b ha hb
  · intro a b ha hb hqa hqb
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
    exact hs a b hab (hord a b ha hb) ((clipped_short D (e+i) _).mpr hqb)
  · intro b _ hqb
    exact (norm_threshold D i _).mpr ((valuation_ge D (e+i) _).mp hqb)

/-- The terminating elementary changes, followed by ordering, give an adapted
basis with the clipped head-order formulation. -/
theorem exists_normAdaptedBasis (i : ℕ) :
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      L.IsNormAdaptedBasis D i v ∧
      ∀ a b : Fin n, a.val = 0 → b.val = 1 →
        (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat ≤
          (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat := by
  obtain ⟨v, hv, _, hord⟩ := exists_normAdaptedBasis_ordered L D i
  exact ⟨v, hv, hord⟩

private theorem clipped_basis_lower (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
        clippedValue D (e+i) (L.Q (v b : Fin n → A))) :
    ∀ a, π^(clippedValue D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A))) ∣
      L.Q (v a : Fin n → A) := by
  intro a
  let z : Fin n := ⟨0, L.rank_pos⟩
  let p := clippedValue D (e+i) (L.Q (v z : Fin n → A))
  have hp := clipped_le D (e+i) (L.Q (v z : Fin n → A))
  by_cases ha0 : a.val = 0
  · have ha : a = z := Fin.ext ha0
    subst a
    exact (clipped_ge D (e+i) p hp _).mp le_rfl
  by_cases ha1 : a.val = 1
  · exact (clipped_ge D (e+i) p hp _).mp (hord z a rfl ha1)
  · exact dvd_trans (pow_dvd_pow π hp)
      ((norm_threshold D i _).mp (hv.tail a (by omega)))

private theorem norm_ideal_lower (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
        clippedValue D (e+i) (L.Q (v b : Fin n → A))) :
    L.normIdeal (L.pairingLattice π i) ≤
      Ideal.span {π^(clippedValue D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A)))} := by
  let p := clippedValue D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A))
  have hp := clipped_le D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A))
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  apply Ideal.mem_span_singleton.mpr
  have hdiag : π^p ∣ ∑ a, (v.repr x a)^2*L.Q (v a : Fin n → A) :=
    Finset.dvd_sum (fun a _ => dvd_mul_of_dvd_right (clipped_basis_lower L D i v hv hord a) _)
  have hcong := (norm_threshold D i _).mp
    (L.normBasisCongruence D i (fun a => (v a : Fin n → A)) (fun a => (v a).property) (v.repr x))
  have hx : (∑ a, v.repr x a • (v a : Fin n → A)) = (x : Fin n → A) := by
    have h := congrArg (fun y : L.pairingLattice π i => (y : Fin n → A)) (v.sum_repr x)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  rw [hx] at hcong
  have he := dvd_trans (pow_dvd_pow π hp) hcong
  convert dvd_add hdiag he using 1 <;> ring

private theorem first_head_canonical (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
        clippedValue D (e+i) (L.Q (v b : Fin n → A))) :
    clippedValue D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A)) =
      min (L.canonicalNormExponent π D.uniformizer_irreducible i) (e+i) := by
  let z : Fin n := ⟨0, L.rank_pos⟩
  let p := clippedValue D (e+i) (L.Q (v z : Fin n → A))
  let ν := L.canonicalNormExponent π D.uniformizer_irreducible i
  have hpT := clipped_le D (e+i) (L.Q (v z : Fin n → A))
  have hpν : p ≤ ν := by
    apply (DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible ν p).mp
    rw [← L.canonicalNormIdeal_eq π D.uniformizer_irreducible i]
    exact norm_ideal_lower L D i v hv hord
  by_cases hp : p < e+i
  · have hνp : ν ≤ p := by
      have hmem := L.norm_mem_normIdeal (L.pairingLattice π i) (v z)
      have hle : Ideal.span {L.Q (v z : Fin n → A)} ≤ L.normIdeal (L.pairingLattice π i) :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have he := (DVR.idealExponent_le_iff π D.uniformizer_irreducible _ _).mpr hle
      have hspec := L.canonicalNormExponent_spec π D.uniformizer_irreducible i
      unfold normExponent at hspec
      have hs := short_value D (e+i) (L.Q (v z : Fin n → A)) hp
      unfold normValue at hs
      rw [← hspec, hs] at he
      exact_mod_cast he
    change p = min ν (e+i)
    omega
  · change p = min ν (e+i)
    omega

private theorem first_head_generator (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
        clippedValue D (e+i) (L.Q (v b : Fin n → A)))
    (hp : clippedValue D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A)) < e+i) :
    L.IsNormGenerator (L.pairingLattice π i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A)) := by
  obtain ⟨u, hu⟩ := short_factor D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A)) hp
  have hn := first_head_canonical L D i v hv hord
  have hν : L.canonicalNormExponent π D.uniformizer_irreducible i =
      clippedValue D (e+i) (L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A)) := by omega
  refine ⟨⟨v ⟨0, L.rank_pos⟩, 0, by simp, by simp⟩, ?_⟩
  rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit,
    L.canonicalNormIdeal_eq π D.uniformizer_irreducible i, hν]

private theorem two_scale_bound (i k : ℕ) (hk : k ≤ e+i) :
    Ideal.span {(2 : A)} * L.scaleIdeal (L.pairingLattice π i) ≤ Ideal.span {π^k} := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha
  have hscale : L.scaleIdeal (L.pairingLattice π i) ≤ Ideal.span {π^i} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact Ideal.mem_span_singleton.mpr (x.property y)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hscale hb)
  apply Ideal.mem_span_singleton.mpr
  apply dvd_trans (pow_dvd_pow π hk)
  apply (norm_threshold D i _).mp
  exact ⟨r*s, by rw [hr, hs]; ring⟩

private theorem second_head_weight (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
        clippedValue D (e+i) (L.Q (v b : Fin n → A))) (b : Fin n) (hb : b.val = 1) :
    clippedValue D (e+i) (L.Q (v b : Fin n → A)) =
      min (L.canonicalWeightExponent π D.uniformizer_irreducible i) (e+i) := by
  classical
  let z : Fin n := ⟨0, L.rank_pos⟩
  let p := clippedValue D (e+i) (L.Q (v z : Fin n → A))
  let q := clippedValue D (e+i) (L.Q (v b : Fin n → A))
  let ν := L.canonicalNormExponent π D.uniformizer_irreducible i
  let ω := L.canonicalWeightExponent π D.uniformizer_irreducible i
  have hpT := clipped_le D (e+i) (L.Q (v z : Fin n → A))
  have hqT := clipped_le D (e+i) (L.Q (v b : Fin n → A))
  have hpq : p ≤ q := hord z b rfl hb
  have hnorm : p = min ν (e+i) := first_head_canonical L D i v hv hord
  have hνω : ν ≤ ω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  by_cases hp : p < e+i
  · have ha := first_head_generator L D i v hv hord hp
    have hJ : L.weightIdeal (L.pairingLattice π i) π ≤ Ideal.span {π^q} := by
      apply L.weightIdeal_minimal_of_basis (L.pairingLattice π i) D v ha (Ideal.span {π^q})
        (two_scale_bound L D i q hqT)
      intro c
      by_cases hc : c = z
      · subst c
        exact ⟨1, by simp [z]⟩
      · refine ⟨0, ?_⟩
        simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
        apply Ideal.mem_span_singleton.mpr
        by_cases hc1 : c.val = 1
        · have hcb : c = b := Fin.ext (hc1.trans hb.symm)
          subst c
          exact (clipped_ge D (e+i) q hqT _).mp le_rfl
        · have hc0 : c.val ≠ 0 := by
            intro hh
            exact hc (Fin.ext hh)
          exact dvd_trans (pow_dvd_pow π hqT)
            ((norm_threshold D i _).mp (hv.tail c (by omega)))
    have hqω : q ≤ ω := by
      apply (DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible ω q).mp
      rw [← L.canonicalWeightIdeal_eq π D.uniformizer_irreducible i]
      exact hJ
    by_cases hq : q < e+i
    · have hpa := (clipped_short D (e+i) (L.Q (v z : Fin n → A))).mp hp
      have hqb := (clipped_short D (e+i) (L.Q (v b : Fin n → A))).mp hq
      have hpar : p % 2 ≠ q % 2 := hv.parity z b rfl hb hpa hqb
      have hpqlt : p < q := by omega
      have hodd : (q-p)%2 = 1 := by omega
      obtain ⟨u, hu⟩ := short_factor D (e+i) (L.Q (v z : Fin n → A)) hp
      obtain ⟨t, ht⟩ := short_factor D (e+i) (L.Q (v b : Fin n → A)) hq
      have hfirst : (u : A)*π^p ∈ L.normGroup (L.pairingLattice π i) := by
        rw [← hu]
        exact ha.1
      have hsecond : (t : A)*π^q ∈ L.normGroup (L.pairingLattice π i) := by
        rw [← ht]
        exact ⟨v b, 0, by simp, by simp⟩
      have hw := L.normGroup_opposite_parity_mem_weight (L.pairingLattice π i) D
        p q u t hpqlt hodd hfirst hsecond
      have hspan : Ideal.span {π^q} ≤ L.weightIdeal (L.pairingLattice π i) π := by
        rw [← Ideal.span_singleton_mul_left_unit t.isUnit]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw)
      have hωq : ω ≤ q := by
        apply (DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible q ω).mp
        rw [← L.canonicalWeightIdeal_eq π D.uniformizer_irreducible i]
        exact hspan
      change q = min ω (e+i)
      omega
    · change q = min ω (e+i)
      omega
  · change q = min ω (e+i)
    omega

/-- The ordered low norm values are the canonical nu/omega values,
clipped at the same e+i. Head order is explicit and supplied by existence. -/
theorem adapted_head_eq_canonical (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat ≤
        (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat) :
    (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v ⟨0, L.rank_pos⟩ : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat =
      min (L.canonicalNormExponent π D.uniformizer_irreducible i) (e+i) ∧
    ∀ b : Fin n, b.val = 1 →
      (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat =
        min (L.canonicalWeightExponent π D.uniformizer_irreducible i) (e+i) := by
  exact ⟨first_head_canonical L D i v hv hord, second_head_weight L D i v hv hord⟩

private theorem normLattice_eq_for_adapted_head (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
        (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat ≤
          (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat) :
    L.normLattice π i = Submodule.span A (Set.range (fun a : Fin n =>
        (if a.val = 0 then π^((e+i-min (L.canonicalNormExponent π D.uniformizer_irreducible i) (e+i)+1)/2)
         else if a.val = 1 then π^((e+i-min (L.canonicalWeightExponent π D.uniformizer_irreducible i) (e+i)+1)/2)
         else 1) • (v a : Fin n → A))) := by
  classical
  have hc := L.adapted_head_eq_canonical D i v hv hord
  have hcoeff : ∀ a : Fin n,
      (if a.val < 2 then π^((e+i-clippedValue D (e+i) (L.Q (v a : Fin n → A))+1)/2) else 1) =
      (if a.val = 0 then π^((e+i-min (L.canonicalNormExponent π D.uniformizer_irreducible i) (e+i)+1)/2)
       else if a.val = 1 then π^((e+i-min (L.canonicalWeightExponent π D.uniformizer_irreducible i) (e+i)+1)/2)
       else 1) := by
    intro a
    by_cases h0 : a.val = 0
    · have ha : a = ⟨0, L.rank_pos⟩ := Fin.ext h0
      have hval : clippedValue D (e+i) (L.Q (v a : Fin n → A)) =
          min (L.canonicalNormExponent π D.uniformizer_irreducible i) (e+i) := by
        rw [ha]
        exact hc.1
      simp only [if_pos (show a.val < 2 by omega), if_pos h0, hval]
    by_cases h1 : a.val = 1
    · simp only [if_pos (show a.val < 2 by omega), if_neg h0, if_pos h1, hc.2 a h1]
    · simp only [if_neg (show ¬a.val < 2 by omega), if_neg h0, if_neg h1]
  have hspan := L.normLattice_eq_of_adapted D i v hv
  change L.normLattice π i = Submodule.span A (Set.range (fun a : Fin n =>
    (if a.val < 2 then π^((e+i-clippedValue D (e+i) (L.Q (v a : Fin n → A))+1)/2)
     else 1) • (v a : Fin n → A))) at hspan
  simpa only [hcoeff] using hspan

/-- The first assertion of the norm-linearization lemma over A: a basis of A_i gives B_i with the canonical nu/omega coefficients. -/
theorem normLattice_eq_canonical_basis (i : ℕ) :
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      L.normLattice π i = Submodule.span A (Set.range (fun a : Fin n =>
        (if a.val = 0 then π^((e+i-min (L.canonicalNormExponent π D.uniformizer_irreducible i) (e+i)+1)/2)
         else if a.val = 1 then π^((e+i-min (L.canonicalWeightExponent π D.uniformizer_irreducible i) (e+i)+1)/2)
         else 1) • (v a : Fin n → A))) := by
  obtain ⟨v, hv, hord⟩ := L.exists_normAdaptedBasis D i
  exact ⟨v, normLattice_eq_for_adapted_head L D i v hv hord⟩

/-- The low weight requires a second basis vector. In rank one, the first
norm generator already accounts for the norms of every basis vector. -/
private theorem second_head_exists_of_low_weight (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v)
    (hord : ∀ a b : Fin n, a.val = 0 → b.val = 1 →
      clippedValue D (e+i) (L.Q (v a : Fin n → A)) ≤
        clippedValue D (e+i) (L.Q (v b : Fin n → A)))
    (hω : L.canonicalWeightExponent π D.uniformizer_irreducible i < e+i) : 1 < n := by
  by_contra hn
  let z : Fin n := ⟨0, L.rank_pos⟩
  have hνω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  have hz : clippedValue D (e+i) (L.Q (v z : Fin n → A)) < e+i := by
    rw [first_head_canonical L D i v hv hord]
    omega
  have ha := first_head_generator L D i v hv hord hz
  have hw : L.weightIdeal (L.pairingLattice π i) π ≤ Ideal.span {π^(e+i)} := by
    apply L.weightIdeal_minimal_of_basis (L.pairingLattice π i) D v ha _
      (two_scale_bound L D i (e+i) le_rfl)
    intro a
    have haz : a = z := by
      apply Fin.ext
      change a.val = 0
      have := a.isLt
      omega
    subst a
    exact ⟨1, by dsimp [z]; simp⟩
  rw [L.canonicalWeightIdeal_eq π D.uniformizer_irreducible i] at hw
  exact (not_le_of_gt hω) ((DVR.span_pow_le_span_pow_iff π
    D.uniformizer_irreducible _ _).mp hw)

/-- The integral basis assertion of Lemma 6.1. The exact valuations
are ordered, including infinity for zero norms. Below the threshold the
two named values occur at their stated, unique indices on the same basis
that gives the norm lattice. -/
theorem exists_ordered_normLattice_basis (i : ℕ) :
    let ν := L.canonicalNormExponent π D.uniformizer_irreducible i
    let ω := L.canonicalWeightExponent π D.uniformizer_irreducible i
    let t := e+i
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      let value (a : Fin n) :=
        DVR.idealExponent π D.uniformizer_irreducible
          (Ideal.span {L.Q (v a : Fin n → A)})
      Monotone value ∧
      (∀ a, value a < (t : ℕ∞) ↔
        (a.val = 0 ∧ ν < t) ∨ (a.val = 1 ∧ ω < t)) ∧
      (∀ a, a.val = 0 → ν < t → value a = (ν : ℕ∞)) ∧
      (∀ a, a.val = 1 → ω < t → value a = (ω : ℕ∞)) ∧
      (ω < t → 1 < n ∧ ν % 2 ≠ ω % 2) ∧
      L.normLattice π i = Submodule.span A (Set.range (fun a : Fin n =>
        (if a.val = 0 then π^((t-min ν t+1)/2)
         else if a.val = 1 then π^((t-min ω t+1)/2)
         else 1) • (v a : Fin n → A))) := by
  obtain ⟨v, hv, hfull, hord⟩ := exists_normAdaptedBasis_ordered L D i
  let ν := L.canonicalNormExponent π D.uniformizer_irreducible i
  let ω := L.canonicalWeightExponent π D.uniformizer_irreducible i
  let t := e+i
  let z : Fin n := ⟨0, L.rank_pos⟩
  let x (a : Fin n) := L.Q (v a : Fin n → A)
  have hν : clippedValue D t (x z) = min ν t :=
    first_head_canonical L D i v hv hord
  have hω (a : Fin n) (ha : a.val = 1) : clippedValue D t (x a) = min ω t :=
    second_head_weight L D i v hv hord a ha
  have hshort (a : Fin n) (k : ℕ) (hk : clippedValue D t (x a) = min k t) :
      normValue D (x a) < (t : ℕ∞) ↔ k < t := by
    rw [← clipped_short D t (x a), hk]
    omega
  have hvalue (a : Fin n) (k : ℕ) (hk : clippedValue D t (x a) = min k t) (hlt : k < t) :
      normValue D (x a) = (k : ℕ∞) := by
    have hclip : clippedValue D t (x a) < t := by rwa [hk, min_eq_left hlt.le]
    rw [short_value D t (x a) hclip, hk, min_eq_left hlt.le]
  refine ⟨v, hfull, ?_, ?_, ?_, ?_, normLattice_eq_for_adapted_head L D i v hv hord⟩
  · intro a
    change normValue D (x a) < (t : ℕ∞) ↔
      (a.val = 0 ∧ ν < t) ∨ (a.val = 1 ∧ ω < t)
    by_cases ha0 : a.val = 0
    · have haz : a = z := Fin.ext ha0
      have h := hshort a ν (by rw [haz]; exact hν)
      simpa only [ha0, zero_ne_one, true_and, false_and, or_false] using h
    by_cases ha1 : a.val = 1
    · simpa only [ha1, one_ne_zero, false_and, true_and, false_or] using hshort a ω (hω a ha1)
    have htail := (norm_threshold D i (x a)).mp (hv.tail a (by omega))
    have hle := (valuation_ge D t (x a)).mpr htail
    simp only [ha0, ha1, false_and, or_false, not_lt_of_ge hle]
  · intro a ha hνt
    have haz : a = z := Fin.ext ha
    exact hvalue a ν (by rw [haz]; exact hν) hνt
  · intro a ha hωt
    exact hvalue a ω (hω a ha) hωt
  · intro hωt
    have hn := second_head_exists_of_low_weight L D i v hv hord hωt
    let o : Fin n := ⟨1, hn⟩
    have hνω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
    have hνt : ν < t := lt_of_le_of_lt hνω hωt
    have hlowν : clippedValue D t (x z) < t := by rwa [hν, min_eq_left hνt.le]
    have hlowω : clippedValue D t (x o) < t := by rwa [hω o rfl, min_eq_left hωt.le]
    have hpar := hv.parity z o rfl rfl
      ((clipped_short D t (x z)).mp hlowν) ((clipped_short D t (x o)).mp hlowω)
    change clippedValue D t (x z) % 2 ≠ clippedValue D t (x o) % 2 at hpar
    rw [hν, hω o rfl, min_eq_left hνt.le, min_eq_left hωt.le] at hpar
    exact ⟨hn, hpar⟩

/-- The three low-norm cases of Lemma 6.1 on the same ordered
basis and with the same formula for the integral norm lattice. -/
theorem exists_ordered_normLattice_basis_cases (i : ℕ) :
    let ν := L.canonicalNormExponent π D.uniformizer_irreducible i
    let ω := L.canonicalWeightExponent π D.uniformizer_irreducible i
    let t := e + i
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice π i),
      let value (a : Fin n) := normValue D (L.Q (v a : Fin n → A))
      Monotone value ∧
      (t ≤ ν → ∀ a, (t : ℕ∞) ≤ value a) ∧
      (ν < t → t ≤ ω →
        (∀ a, value a < (t : ℕ∞) ↔ a.val = 0) ∧
        (∀ a, a.val = 0 → value a = (ν : ℕ∞))) ∧
      (ω < t →
        1 < n ∧ ν % 2 ≠ ω % 2 ∧
        (∀ a, value a < (t : ℕ∞) ↔ a.val = 0 ∨ a.val = 1) ∧
        (∀ a, a.val = 0 → value a = (ν : ℕ∞)) ∧
        (∀ a, a.val = 1 → value a = (ω : ℕ∞))) ∧
      L.normLattice π i = Submodule.span A (Set.range (fun a : Fin n =>
        (if a.val = 0 then π ^ ((t - min ν t + 1) / 2)
         else if a.val = 1 then π ^ ((t - min ω t + 1) / 2)
         else 1) • (v a : Fin n → A))) := by
  let ν := L.canonicalNormExponent π D.uniformizer_irreducible i
  let ω := L.canonicalWeightExponent π D.uniformizer_irreducible i
  let t := e + i
  have hνω : ν ≤ ω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  obtain ⟨v, hord, hlow, hzero, hone, hparity, hspan⟩ := L.exists_ordered_normLattice_basis D i
  refine ⟨v, hord, ?_, ?_, ?_, hspan⟩
  · intro hν a
    have hν' : ¬ ν < t := not_lt_of_ge hν
    have hω' : ¬ ω < t := not_lt_of_ge (hν.trans hνω)
    exact le_of_not_gt (fun ha => (hlow a).mp ha |>.elim
      (fun h => hν' h.2) (fun h => hω' h.2))
  · intro hν hω
    refine ⟨fun a => ?_, fun a ha => hzero a ha hν⟩
    simpa only [hν, not_lt_of_ge hω, and_true, and_false, or_false] using hlow a
  · intro hω
    have hν : ν < t := hνω.trans_lt hω
    obtain ⟨hn, hp⟩ := hparity hω
    refine ⟨hn, hp, fun a => ?_, fun a ha => hzero a ha hν,
      fun a ha => hone a ha hω⟩
    exact ⟨fun h => ((hlow a).mp h).imp And.left And.left,
      fun h => (hlow a).mpr (h.imp (fun ha => ⟨ha, hν⟩) (fun ha => ⟨ha, hω⟩))⟩

end LocalDensityMass.BasedLattice
