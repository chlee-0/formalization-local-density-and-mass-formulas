import LocalDensityMass.Lattice.NormGroupReduction
import Mathlib.Algebra.CharP.Reduced

/-! Finite valuation-layer square approximation over the dyadic residue
map. The proofs use finite characteristic-two residue, not completeness. -/

noncomputable section
namespace LocalDensityMass.DyadicBase
variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : LocalDensityMass.DyadicBase A κ)

/-- An A-square matches any prescribed coefficient in a layer of the same parity. -/
theorem square_layer (u : Aˣ) (ν m : ℕ) (c : A) :
    ∃ t : A, D.uniformizer^(ν+2*m)*c - ((u : A)*D.uniformizer^ν)*t^2 ∈
      Ideal.span {D.uniformizer^(ν+2*m+1)} := by
  obtain ⟨s,hs⟩ := isSquare_of_charTwo' (D.reduction c / D.reduction (u : A))
  obtain ⟨r,hr⟩ := D.reduction_surjective s
  have hu : D.reduction (u : A) ≠ 0 := (u.isUnit.map D.reduction).ne_zero
  have hres : D.reduction c = D.reduction (u : A)*(D.reduction r)^2 := by
    rw [hr, mul_comm _ (s^2)]
    exact (div_eq_iff hu).mp (by simpa [pow_two] using hs)
  have hz : D.reduction (c-(u : A)*r^2) = 0 := by
    simp only [map_sub,map_mul,map_pow,hres,sub_self]
  have hd : D.uniformizer ∣ c-(u : A)*r^2 := by
    apply Ideal.mem_span_singleton.mp
    rw [← D.reduction_kernel]
    exact hz
  obtain ⟨b,hb⟩ := hd
  refine ⟨D.uniformizer^m*r,Ideal.mem_span_singleton.mpr ⟨b,?_⟩⟩
  calc
    D.uniformizer^(ν+2*m)*c - ((u : A)*D.uniformizer^ν)*(D.uniformizer^m*r)^2 =
        D.uniformizer^(ν+2*m)*(c-(u : A)*r^2) := by
      simp only [pow_add,pow_mul,pow_two]; ring
    _ = D.uniformizer^(ν+2*m+1)*b := by rw [hb,pow_succ]; ring

/-- Lift layer representatives finitely many times to a known ideal inside G. -/
theorem group_contains_tail (G : AddSubgroup A) (N M : ℕ) (hNM : N ≤ M)
    (hbase : (Ideal.span {D.uniformizer^M}).toAddSubgroup ≤ G)
    (hlayer : ∀ j, N ≤ j → j < M → ∀ c : A,
      ∃ g ∈ G, D.uniformizer^j*c-g ∈ Ideal.span {D.uniformizer^(j+1)}) :
    (Ideal.span {D.uniformizer^N}).toAddSubgroup ≤ G := by
  apply Nat.decreasingInduction' (m := N) (n := M) (motive := fun j =>
    (Ideal.span {D.uniformizer^j}).toAddSubgroup ≤ G) ?_ hNM hbase
  intro j hj hNj ih z hz
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨g,hg,hd⟩ := hlayer j hNj hj c
  have h := G.add_mem (ih hd) hg
  simpa using h

/-- Opposite-parity generators cover every layer above the lower boundary k−1. -/
theorem opposite_parity_tail (G : AddSubgroup A)
    (hsquare : ∀ r : A, ∀ z ∈ G, r^2*z ∈ G)
    (ν k M : ℕ) (u v : Aˣ) (hνk : ν < k) (hpar : (k-ν)%2 = 1)
    (ha : (u : A)*D.uniformizer^ν ∈ G) (hb : (v : A)*D.uniformizer^k ∈ G)
    (hbase : (Ideal.span {D.uniformizer^M}).toAddSubgroup ≤ G) :
    (Ideal.span {D.uniformizer^(k-1)}).toAddSubgroup ≤ G := by
  by_cases hNM : k-1 ≤ M
  · apply D.group_contains_tail G (k-1) M hNM hbase
    intro j hNj hj c
    by_cases heven : (j-ν)%2 = 0
    · have hνj : ν ≤ j := by omega
      have hrepr : ν+2*((j-ν)/2) = j := by omega
      obtain ⟨t,ht⟩ := D.square_layer u ν ((j-ν)/2) c
      rw [hrepr] at ht
      exact ⟨(u : A)*D.uniformizer^ν*t^2,
        by simpa [mul_comm] using hsquare t _ ha,ht⟩
    · have hkj : k ≤ j := by omega
      have hrepr : k+2*((j-k)/2) = j := by omega
      obtain ⟨t,ht⟩ := D.square_layer v k ((j-k)/2) c
      rw [hrepr] at ht
      exact ⟨(v : A)*D.uniformizer^k*t^2,
        by simpa [mul_comm] using hsquare t _ hb,ht⟩
  · exact le_trans ((LocalDensityMass.DVR.span_pow_le_span_pow_iff
      D.uniformizer D.uniformizer_irreducible (k-1) M).mpr (by omega)) hbase

end LocalDensityMass.DyadicBase

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (S : Submodule A (Fin n → A))
variable (D : LocalDensityMass.DyadicBase A κ)

/-- A norm-group element of opposite valuation parity lies in weight.
The ideal-core maximality absorbs it after finite layer lifting. -/
theorem normGroup_opposite_parity_mem_weight (ν k : ℕ) (u v : Aˣ)
    (hνk : ν < k) (hpar : (k-ν)%2 = 1)
    (ha : (u : A)*D.uniformizer^ν ∈ L.normGroup S)
    (hb : (v : A)*D.uniformizer^k ∈ L.normGroup S) :
    (v : A)*D.uniformizer^k ∈ L.weightIdeal S D.uniformizer := by
  have hW : L.weightIdeal S D.uniformizer ≠ ⊥ := by
    have hm := L.two_mul_mem_weightIdeal S D.uniformizer
      (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha))
    intro hz
    rw [hz] at hm
    exact mul_ne_zero two_ne_zero
      (mul_ne_zero u.ne_zero (pow_ne_zero _ D.uniformizer_irreducible.ne_zero)) hm
  obtain ⟨M,hM⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    hW D.uniformizer_irreducible
  have htail : (Ideal.span {D.uniformizer^(k-1)}).toAddSubgroup ≤ L.normGroup S :=
    D.opposite_parity_tail (L.normGroup S) (fun r z hz => L.normGroup_square_smul S r hz)
      ν k M u v hνk hpar ha hb (by rw [← hM]; exact L.weightIdeal_le_normGroup S _)
  have hcore : Ideal.span {D.uniformizer^(k-1)} ≤ L.normGroupCore S :=
    (L.ideal_le_normGroupCore_iff S _).mpr htail
  have hkm : k-1+1 = k := by omega
  have hp : D.uniformizer^k ∈ L.weightIdeal S D.uniformizer := by
    have hm := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self D.uniformizer)
      (hcore (Ideal.mem_span_singleton_self (D.uniformizer^(k-1))))
    apply (show Ideal.span {D.uniformizer}*L.normGroupCore S ≤
      L.weightIdeal S D.uniformizer from le_sup_right)
    have heq : D.uniformizer*D.uniformizer^(k-1) = D.uniformizer^k := by
      rw [mul_comm,← pow_succ,hkm]
    exact heq ▸ hm
  exact (L.weightIdeal S D.uniformizer).mul_mem_left _ hp

/-- O'Meara's norm-group decomposition for the integral carriers and
any norm generator, over arbitrary dyadic ramification. -/
theorem normGroupDecomposition_of_generator {a : A} (ha : L.IsNormGenerator S a) :
    L.HasNormGroupDecomposition S D.uniformizer a := by
  by_cases ha0 : a = 0
  · have hN : L.normIdeal S = ⊥ := by rw [← ha.2,ha0]; simp
    intro z
    constructor
    · intro hz
      have hz0 : z = 0 := by
        have hm := L.normGroup_le_normIdeal S hz
        rw [hN] at hm
        exact hm
      exact ⟨0,0,by simp,by simp [hz0]⟩
    · rintro ⟨t,w,hw,rfl⟩
      simpa [ha0] using L.weightIdeal_le_normGroup S D.uniformizer hw
  obtain ⟨ν,u,haeq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ha0 D.uniformizer_irreducible
  have hN : L.normIdeal S = Ideal.span {D.uniformizer^ν} := by
    rw [← ha.2,haeq,Ideal.span_singleton_mul_left_unit u.isUnit]
  have hW : L.weightIdeal S D.uniformizer ≠ ⊥ := by
    have hm := L.two_mul_mem_weightIdeal S D.uniformizer
      (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha.1))
    intro hz
    rw [hz] at hm
    exact mul_ne_zero two_ne_zero ha0 hm
  obtain ⟨ω,hω⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    hW D.uniformizer_irreducible
  have hνω : ν ≤ ω := by
    apply (LocalDensityMass.DVR.span_pow_le_span_pow_iff
      D.uniformizer D.uniformizer_irreducible ω ν).mp
    rw [← hω,← hN]
    exact L.weightIdeal_le_normIdeal S _
  let T := L.squareWeightGroup S D.uniformizer a
    (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha.1))
  have hbase : ∀ z ∈ L.normGroup S, D.uniformizer^ω ∣ z → z ∈ T := by
    intro z hz hd
    apply L.weightIdeal_le_squareWeightGroup S D.uniformizer a _
    rw [hω]
    exact Ideal.mem_span_singleton.mpr hd
  have hstep : ∀ j < ω, ν ≤ j →
      (∀ z ∈ L.normGroup S, D.uniformizer^(j+1) ∣ z → z ∈ T) →
        ∀ z ∈ L.normGroup S, D.uniformizer^j ∣ z → z ∈ T := by
    intro j hj hνj ih z hz hd
    by_cases hd' : D.uniformizer^(j+1) ∣ z
    · exact ih z hz hd'
    have hz0 : z ≠ 0 := by intro h; apply hd'; simp [h]
    obtain ⟨k,v,hzeq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      hz0 D.uniformizer_irreducible
    have hkj : j ≤ k := by
      apply (LocalDensityMass.DVR.span_pow_le_span_pow_iff
        D.uniformizer D.uniformizer_irreducible k j).mp
      rw [← Ideal.span_singleton_mul_left_unit v.isUnit,← hzeq]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr hd)
    have hkj' : k ≤ j := by
      by_contra hn
      apply hd'
      rw [hzeq]
      exact dvd_mul_of_dvd_right (pow_dvd_pow D.uniformizer (by omega : j+1 ≤ k)) _
    have hkeq : k = j := by omega
    subst k
    by_cases heven : (j-ν)%2 = 0
    · have hrepr : ν+2*((j-ν)/2) = j := by omega
      obtain ⟨t,ht⟩ := D.square_layer u ν ((j-ν)/2) (v : A)
      rw [hrepr,← haeq] at ht
      have he : D.uniformizer^(j+1) ∣ z-a*t^2 := by
        apply Ideal.mem_span_singleton.mp
        simpa [hzeq,mul_comm] using ht
      have hg : z-a*t^2 ∈ L.normGroup S := (L.normGroup S).sub_mem hz
        (by simpa [mul_comm] using L.normGroup_square_smul S t ha.1)
      have htT : a*t^2 ∈ T := ⟨t,0,by simp,by simp⟩
      simpa using T.add_mem (ih _ hg he) htT
    · have hodd : (j-ν)%2 = 1 := by omega
      have hνj' : ν < j := by omega
      have hw := L.normGroup_opposite_parity_mem_weight S D ν j u v hνj' hodd
        (haeq ▸ ha.1) (hzeq ▸ hz)
      apply L.weightIdeal_le_squareWeightGroup S D.uniformizer a _
      simpa [hzeq] using hw
  have hall : ∀ z ∈ L.normGroup S, D.uniformizer^ν ∣ z → z ∈ T :=
    Nat.decreasingInduction' hstep hνω hbase
  intro z
  constructor
  · intro hz
    apply hall z hz
    apply Ideal.mem_span_singleton.mp
    rw [← hN]
    exact L.normGroup_le_normIdeal S hz
  · exact fun hz => L.squareWeightGroup_le_normGroup S D.uniformizer a ha.1 hz

/-- Canonical finite square equations now have genuine solutions. -/
theorem canonicalSquareSolutions_nonempty (i : ℕ)
    (j : Fin (Module.finrank A (L.pairingLattice D.uniformizer i))) :
    Nonempty (L.CanonicalSquareSolutions D i j) :=
  (L.canonicalNormGroupDecomposition_iff_finite_solutions D i).mp
    (L.normGroupDecomposition_of_generator (L.pairingLattice D.uniformizer i) D
      (L.canonicalNormGenerator_spec D.uniformizer D.uniformizer_irreducible i)) j

/-- The statement in F holds for every fractional norm generator
of the transported integral submodule. Square coefficients still lie in A. -/
theorem fractionalNormGroupDecomposition_of_generator {a : F}
    (ha : L.IsFractionalNormGenerator S a) :
    L.HasFractionalNormGroupDecomposition S D.uniformizer a := by
  obtain ⟨b,rfl,hb⟩ := ha.exists_integral L S
  exact (L.fractionalNormGroupDecomposition_algebraMap_iff S D.uniformizer b).mpr
    (L.normGroupDecomposition_of_generator S D hb)

/-- Natural valuation membership for a norm generator and weight.
The finite exponents are specifications of the ideals, not substituted data. -/
theorem normGroup_valuation_criterion (ν ω : ℕ) (u : Aˣ)
    (ha : L.IsNormGenerator S ((u : A)*D.uniformizer^ν))
    (hW : L.weightIdeal S D.uniformizer = Ideal.span {D.uniformizer^ω}) (r : ℕ) :
    (∃ b ∈ L.normGroup S, IsDiscreteValuationRing.addVal A b = (r : ℕ∞)) ↔
      ν ≤ r ∧ ((r-ν)%2 = 0 ∨ ω ≤ r) := by
  have hN : L.normIdeal S = Ideal.span {D.uniformizer^ν} := by
    rw [← ha.2,Ideal.span_singleton_mul_left_unit u.isUnit]
  constructor
  · rintro ⟨b,hb,hbr⟩
    have hb0 : b ≠ 0 := by
      intro h; rw [h,IsDiscreteValuationRing.addVal_zero] at hbr
      exact ENat.top_ne_coe r hbr
    obtain ⟨k,v,hbk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      hb0 D.uniformizer_irreducible
    have hkr : k = r := ENat.coe_inj.mp
      ((IsDiscreteValuationRing.addVal_def b v D.uniformizer_irreducible k hbk).symm.trans hbr)
    subst k
    have lower : ν ≤ r := by
      apply (LocalDensityMass.DVR.span_pow_le_span_pow_iff
        D.uniformizer D.uniformizer_irreducible r ν).mp
      rw [← Ideal.span_singleton_mul_left_unit v.isUnit,← hbk,← hN]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (L.normGroup_le_normIdeal S hb)
    refine ⟨lower,?_⟩
    by_cases heven : (r-ν)%2 = 0
    · exact Or.inl heven
    · right
      have hw := L.normGroup_opposite_parity_mem_weight S D ν r u v
        (by omega) (by omega) ha.1 (hbk ▸ hb)
      apply (LocalDensityMass.DVR.span_pow_le_span_pow_iff
        D.uniformizer D.uniformizer_irreducible r ω).mp
      rw [← Ideal.span_singleton_mul_left_unit v.isUnit,← hW]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hw
  · rintro ⟨lower,heven | hωr⟩
    · have hrepr : ν+2*((r-ν)/2) = r := by omega
      have heq : ((u : A)*D.uniformizer^ν)*(D.uniformizer^((r-ν)/2))^2 =
          (u : A)*D.uniformizer^r := by
        calc
          _ = (u : A)*D.uniformizer^(ν+2*((r-ν)/2)) := by
            simp only [pow_add,pow_mul]; ring
          _ = _ := by rw [hrepr]
      refine ⟨(u : A)*D.uniformizer^r,?_,
        IsDiscreteValuationRing.addVal_def _ u D.uniformizer_irreducible r rfl⟩
      rw [← heq]
      simpa [mul_comm] using L.normGroup_square_smul S (D.uniformizer^((r-ν)/2)) ha.1
    · refine ⟨D.uniformizer^r,?_,
        IsDiscreteValuationRing.addVal_def _ 1 D.uniformizer_irreducible r (by simp)⟩
      apply L.weightIdeal_le_normGroup S D.uniformizer
      rw [hW]
      exact Ideal.mem_span_singleton.mpr (pow_dvd_pow D.uniformizer hωr)

/-- Source eq:beta-value-indicator for A_i and natural valuation r. -/
theorem canonicalNormGroup_valuation_criterion (i r : ℕ) :
    (∃ b ∈ L.normGroup (L.pairingLattice D.uniformizer i),
      IsDiscreteValuationRing.addVal A b = (r : ℕ∞)) ↔
    L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i ≤ r ∧
      ((r-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)%2 = 0 ∨
        L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i ≤ r) := by
  obtain ⟨ν,u,heq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (L.canonicalNormGenerator_ne_zero D.uniformizer D.uniformizer_irreducible i)
    D.uniformizer_irreducible
  have hν : ν = L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i :=
    ENat.coe_inj.mp ((IsDiscreteValuationRing.addVal_def _ u D.uniformizer_irreducible ν heq).symm.trans
      (L.canonicalNormGenerator_valuation D.uniformizer D.uniformizer_irreducible i))
  subst ν
  exact L.normGroup_valuation_criterion (L.pairingLattice D.uniformizer i) D _ _ u
    (heq ▸ L.canonicalNormGenerator_spec D.uniformizer D.uniformizer_irreducible i)
    (L.canonicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible i) r


/-- If weight strictly exceeds 2 scale, its exponent has opposite parity to
a norm generator. This is the paper’s O'Meara 93A parity rule. -/
theorem weight_parity_of_ne_two_scale (ν ω : ℕ) (u : Aˣ)
    (ha : L.IsNormGenerator S ((u : A)*D.uniformizer^ν))
    (hW : L.weightIdeal S D.uniformizer = Ideal.span {D.uniformizer^ω})
    (hne : L.weightIdeal S D.uniformizer ≠ Ideal.span {(2 : A)}*L.scaleIdeal S) :
    (ω-ν)%2 = 1 := by
  have hN : L.normIdeal S = Ideal.span {D.uniformizer^ν} := by
    rw [← ha.2,Ideal.span_singleton_mul_left_unit u.isUnit]
  have hWcore : L.weightIdeal S D.uniformizer =
      Ideal.span {D.uniformizer}*L.normGroupCore S := by
    rcases le_total
      (LocalDensityMass.DVR.idealExponent D.uniformizer D.uniformizer_irreducible
        (Ideal.span {(2 : A)}*L.scaleIdeal S))
      (LocalDensityMass.DVR.idealExponent D.uniformizer D.uniformizer_irreducible
        (Ideal.span {D.uniformizer}*L.normGroupCore S)) with h | h
    · have hle := (LocalDensityMass.DVR.idealExponent_le_iff
        D.uniformizer D.uniformizer_irreducible _ _).mp h
      exact False.elim (hne (sup_eq_left.mpr hle))
    · exact sup_eq_right.mpr ((LocalDensityMass.DVR.idealExponent_le_iff
        D.uniformizer D.uniformizer_irreducible _ _).mp h)
  have hcore0 : L.normGroupCore S ≠ ⊥ := by
    intro h
    have heq : Ideal.span {D.uniformizer^ω} = ⊥ := by rw [← hW,hWcore,h]; simp
    exact LocalDensityMass.DVR.span_pow_ne_bot D.uniformizer D.uniformizer_irreducible ω heq
  obtain ⟨c,hc⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    hcore0 D.uniformizer_irreducible
  have hωc : ω = c+1 := by
    have hspan : Ideal.span {D.uniformizer^ω} = Ideal.span {D.uniformizer^(c+1)} := by
      rw [← hW,hWcore,hc,Ideal.span_singleton_mul_span_singleton,pow_succ']
    exact ENat.coe_inj.mp (by
      simpa only [LocalDensityMass.DVR.idealExponent_span_pow] using
        congrArg (LocalDensityMass.DVR.idealExponent D.uniformizer D.uniformizer_irreducible) hspan)
  have hcg : D.uniformizer^c ∈ L.normGroup S :=
    L.normGroupCore_le_normGroup S (hc ▸ Ideal.mem_span_singleton_self _)
  have hνc : ν ≤ c := by
    apply (LocalDensityMass.DVR.span_pow_le_span_pow_iff
      D.uniformizer D.uniformizer_irreducible c ν).mp
    rw [← hN]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (L.normGroup_le_normIdeal S hcg)
  by_contra hn
  have hνc' : ν < c := by omega
  have hp : (c-ν)%2 = 1 := by omega
  have hw := L.normGroup_opposite_parity_mem_weight S D ν c u 1 hνc' hp ha.1
    (by simpa using hcg)
  have hbad : c+1 ≤ c := by
    apply (LocalDensityMass.DVR.span_pow_le_span_pow_iff
      D.uniformizer D.uniformizer_irreducible c (c+1)).mp
    rw [← hωc,← hW]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (by simpa using hw)
  omega

/-- Canonical norm/weight parity, retaining the source inequality premise. -/
theorem canonicalWeight_parity_of_ne_two_scale (i : ℕ)
    (hne : L.weightIdeal (L.pairingLattice D.uniformizer i) D.uniformizer ≠
      Ideal.span {(2 : A)}*L.scaleIdeal (L.pairingLattice D.uniformizer i)) :
    (L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i -
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)%2 = 1 := by
  obtain ⟨ν,u,heq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (L.canonicalNormGenerator_ne_zero D.uniformizer D.uniformizer_irreducible i)
    D.uniformizer_irreducible
  have hν : ν = L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i :=
    ENat.coe_inj.mp ((IsDiscreteValuationRing.addVal_def _ u D.uniformizer_irreducible ν heq).symm.trans
      (L.canonicalNormGenerator_valuation D.uniformizer D.uniformizer_irreducible i))
  subst ν
  exact L.weight_parity_of_ne_two_scale (L.pairingLattice D.uniformizer i) D _ _ u
    (heq ▸ L.canonicalNormGenerator_spec D.uniformizer D.uniformizer_irreducible i)
    (L.canonicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible i) hne


end LocalDensityMass.BasedLattice
