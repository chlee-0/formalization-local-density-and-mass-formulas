import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Metrizable.Basic

/-! Finite clopen component partitions give complete orthogonal
idempotents in the ring itself, without reducedness or a component certificate. -/
noncomputable section
open TopologicalSpace Topology
namespace LocalDensityMass
universe u

/-- The connected-component quotient is T1: its singleton preimages
are the closed connected components. -/
theorem connectedComponents_t1 (X : Type u) [TopologicalSpace X] :
    T1Space (ConnectedComponents X) := by
  constructor
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  apply ConnectedComponents.isQuotientMap_coe.isClosed_preimage.mp
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

/-- Finite component quotients carry their discrete topology. -/
theorem connectedComponents_discrete (X : Type u) [TopologicalSpace X]
    [Finite (ConnectedComponents X)] : DiscreteTopology (ConnectedComponents X) := by
  letI := connectedComponents_t1 X
  infer_instance

namespace FiniteComponentIdempotents
variable {R C : Type u} [CommRing R] [TopologicalSpace C] [DiscreteTopology C]
variable (q : PrimeSpectrum R → C) (hq : Continuous q)

/-- The clopen fibre of the component-class map. -/
def fiber (c : C) : Clopens (PrimeSpectrum R) :=
  ⟨q ⁻¹' {c}, ⟨isClosed_singleton.preimage hq, isOpen_discrete {c} |>.preimage hq⟩⟩

/-- Its unique idempotent in the base ring. -/
def idempotent (c : C) : R :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm (fiber q hq c)).val

/-- Idempotence is constructed by the clopen correspondence. -/
theorem idempotent_idem (c : C) : IsIdempotentElem (idempotent q hq c) :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm (fiber q hq c)).property

/-- The whole basic open is precisely the component fibre. -/
theorem idempotent_basicOpen (c : C) :
    PrimeSpectrum.basicOpen (idempotent q hq c) = (fiber q hq c).toOpens :=
  PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm _

/-- Every prime evaluates the exact component membership. -/
theorem idempotent_not_mem (c : C) (p : PrimeSpectrum R) :
    idempotent q hq c ∉ p.asIdeal ↔ q p = c := by
  change p ∈ PrimeSpectrum.basicOpen (idempotent q hq c) ↔ _
  rw [idempotent_basicOpen]
  rfl

/-- Distinct component fibres give orthogonal idempotents. -/
theorem idempotents_orthogonal : OrthogonalIdempotents (idempotent q hq) where
  idem := idempotent_idem q hq
  ortho := by
    intro c d hcd
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem
      ((idempotent_idem q hq c).mul (idempotent_idem q hq d)) IsIdempotentElem.zero
    rw [PrimeSpectrum.basicOpen_mul, idempotent_basicOpen, idempotent_basicOpen,
      PrimeSpectrum.basicOpen_zero]
    ext p
    change (q p = c ∧ q p = d) ↔ False
    exact iff_false_intro (fun ⟨hc, hd⟩ => hcd (hc.symm.trans hd))

variable [Fintype C]

/-- The orthogonal sum is one, because every prime is in its fibre.
No radical-to-zero/reducedness assertion is needed. -/
theorem idempotents_sum_one : ∑ c, idempotent q hq c = 1 := by
  classical
  have he := idempotents_orthogonal q hq
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem
    (he.isIdempotentElem_sum (s := Finset.univ)) IsIdempotentElem.one
  rw [PrimeSpectrum.basicOpen_one]
  ext p
  change (∑ c, idempotent q hq c) ∉ p.asIdeal ↔ True
  rw [iff_true]
  intro hp
  have hmul : idempotent q hq (q p) * ∑ c, idempotent q hq c = idempotent q hq (q p) :=
    he.mul_sum_of_mem (Finset.mem_univ _)
  have hmem := p.asIdeal.mul_mem_left (idempotent q hq (q p)) hp
  rw [hmul] at hmem
  exact (idempotent_not_mem q hq (q p) p).mpr rfl hmem

/-- Complete orthogonal idempotents belong to the ring and full partition. -/
theorem idempotents_complete : CompleteOrthogonalIdempotents (idempotent q hq) :=
  { idempotents_orthogonal q hq with complete := idempotents_sum_one q hq }

variable {K : Type u} [CommRing K] [Algebra K R]

/-- Component functions map into the base ring by the complete
orthogonal idempotents, retaining every coefficient of the finite sum. -/
def splitAlgebraMap : (C → K) →ₐ[K] R := by
  classical
  let e := idempotent q hq
  have he := idempotents_complete q hq
  refine {
    toFun := fun f => ∑ c, algebraMap K R (f c) * e c
    map_zero' := by simp
    map_one' := by simpa [e] using he.complete
    map_add' := fun f g => by simp [map_add, add_mul, Finset.sum_add_distrib]
    map_mul' := fun f g => ?_
    commutes' := fun k => ?_ }
  · have hterm (c d : C) :
        (algebraMap K R (f c) * e c) * (algebraMap K R (g d) * e d) =
          if c = d then algebraMap K R ((f c) * (g c)) * e c else 0 := by
      rw [mul_mul_mul_comm, he.toOrthogonalIdempotents.mul_eq]
      split_ifs with h
      · subst d
        rw [map_mul]
      · simp
    symm
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, hterm]
    simp
  · change (∑ c, algebraMap K R k * e c) = algebraMap K R k
    rw [← Finset.mul_sum, he.complete, mul_one]

/-- The entire function coefficient formula is literal. -/
theorem splitAlgebraMap_apply (f : C → K) :
    splitAlgebraMap q hq f = ∑ c, algebraMap K R (f c) * idempotent q hq c := rfl

/-- Every component characteristic function maps to its idempotent. -/
theorem splitAlgebraMap_single [DecidableEq C] (c : C) :
    splitAlgebraMap (K := K) q hq (Pi.single c 1) = idempotent q hq c := by
  classical
  simp [splitAlgebraMap, Pi.single_apply]

omit [TopologicalSpace C] [DiscreteTopology C] in
/-- Literal finite product of scalar rings is genuinely finite etale. -/
theorem split_finiteEtale : Module.Finite K (C → K) ∧ Algebra.Etale K (C → K) := by
  exact ⟨inferInstance, ⟨inferInstance, inferInstance⟩⟩

section Field
variable {k : Type u} [Field k] [Algebra k R]

omit [Fintype C] in
/-- In every prime quotient the constructed idempotents are exactly the zero/one characteristic values of its component, without reducedness. -/
theorem idempotent_quotient [DecidableEq C] (p : PrimeSpectrum R) (c : C) :
    (Ideal.Quotient.mkₐ k p.asIdeal) (idempotent q hq c) =
      if q p = c then 1 else 0 := by
  classical
  let φ := Ideal.Quotient.mkₐ k p.asIdeal
  have he := (idempotent_idem q hq c).map φ
  by_cases hc : q p = c
  · rw [if_pos hc]
    have hn : φ (idempotent q hq c) ≠ 0 := by
      intro h
      exact (idempotent_not_mem q hq c p).mpr hc (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hz : φ (idempotent q hq c) * (φ (idempotent q hq c) - 1) = 0 := by
      rw [mul_sub, he.eq, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
  · rw [if_neg hc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      by_contra hn
      exact hc ((idempotent_not_mem q hq c p).mp hn))

/-- Every component-function coefficient is evaluated in the prime
quotient by its component class. -/
theorem splitAlgebraMap_quotient (p : PrimeSpectrum R) (f : C → k) :
    (Ideal.Quotient.mkₐ k p.asIdeal) (splitAlgebraMap q hq f) =
      algebraMap k (R ⧸ p.asIdeal) (f (q p)) := by
  classical
  rw [splitAlgebraMap_apply, map_sum]
  simp_rw [map_mul, idempotent_quotient, AlgHom.commutes]
  simp

/-- Entire prime ideal preimage is the component evaluation kernel. -/
theorem splitAlgebraMap_mem_prime (p : PrimeSpectrum R) (f : C → k) :
    splitAlgebraMap q hq f ∈ p.asIdeal ↔ f (q p) = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change (Ideal.Quotient.mkₐ k p.asIdeal) (splitAlgebraMap q hq f) = 0 ↔ _
  rw [splitAlgebraMap_quotient]
  exact map_eq_zero_iff _ (RingHom.injective (algebraMap k (R ⧸ p.asIdeal)))

/-- Scalar evaluation gives the split target prime for every class. -/
def splitPrimePoint (c : C) : PrimeSpectrum (C → k) :=
  PrimeSpectrum.comap (Pi.evalAlgHom k (fun _ : C => k) c).toRingHom
    ⟨⊥, inferInstance⟩

/-- Exact scheme point law: the whole prime map is literal class evaluation. -/
theorem splitAlgebraMap_comap (p : PrimeSpectrum R) :
    PrimeSpectrum.comap (splitAlgebraMap (K := k) q hq).toRingHom p =
      splitPrimePoint (k := k) (q p) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro f
  change splitAlgebraMap q hq f ∈ p.asIdeal ↔ f (q p) ∈ (⊥ : Ideal k)
  rw [Ideal.mem_bot]
  exact splitAlgebraMap_mem_prime q hq p f

omit [TopologicalSpace C] [DiscreteTopology C] [Fintype C] in
/-- Different classes give different entire split target primes. -/
theorem splitPrimePoint_injective : Function.Injective (splitPrimePoint (k := k) (C := C)) := by
  classical
  intro c d h
  by_contra hcd
  have hm : Pi.single c (1 : k) ∈ (splitPrimePoint (k := k) d).asIdeal := by
    change Pi.single (M := fun _ : C => k) c (1 : k) d ∈ (⊥ : Ideal k)
    simp only [Ideal.mem_bot, Pi.single_apply, if_neg (Ne.symm hcd)]
  have hn : Pi.single c (1 : k) ∉ (splitPrimePoint (k := k) c).asIdeal := by
    change Pi.single (M := fun _ : C => k) c (1 : k) c ∉ (⊥ : Ideal k)
    simp only [Ideal.mem_bot, Pi.single_eq_same, one_ne_zero, not_false_eq_true]
  rw [← h] at hm
  exact hn hm

omit [TopologicalSpace C] [DiscreteTopology C] in
/-- Every prime of the finite product of fields is component evaluation. -/
theorem splitPrimePoint_surjective : Function.Surjective (splitPrimePoint (k := k) (C := C)) := by
  classical
  intro p
  let e : C → (C → k) := fun c => Pi.single c 1
  have he : CompleteOrthogonalIdempotents e := CompleteOrthogonalIdempotents.single (fun _ : C => k)
  let φ := Ideal.Quotient.mkₐ k p.asIdeal
  have hex : ∃ c, φ (e c) ≠ 0 := by
    by_contra! hn
    have hs : ∑ c, φ (e c) = 1 := by rw [← map_sum, he.complete, map_one]
    simp only [hn, Finset.sum_const_zero] at hs
    exact zero_ne_one hs
  obtain ⟨c, hc⟩ := hex
  have hi : φ (e c) = 1 := by
    have h := (he.idem c).map φ
    have hz : φ (e c) * (φ (e c) - 1) = 0 := by rw [mul_sub, h.eq, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)
  have hv (f : C → k) : φ f = algebraMap k ((C → k) ⧸ p.asIdeal) (f c) := by
    have hm : e c * f = algebraMap k (C → k) (f c) * e c := by
      ext d
      simp only [e, Pi.mul_apply, Pi.algebraMap_apply, Pi.single_apply]
      split_ifs with h
      · subst d; simp
      · simp
    have h := congrArg φ hm
    simpa only [map_mul, hi, one_mul, mul_one, AlgHom.commutes] using h
  refine ⟨c, ?_⟩
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro f
  change f c ∈ (⊥ : Ideal k) ↔ f ∈ p.asIdeal
  rw [Ideal.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
  change f c = 0 ↔ φ f = 0
  rw [hv]
  exact (map_eq_zero_iff _ (RingHom.injective
    (algebraMap k ((C → k) ⧸ p.asIdeal)))).symm

/-- Class coverage makes the entire split coordinate map injective. -/
theorem splitAlgebraMap_injective (hs : Function.Surjective q) :
    Function.Injective (splitAlgebraMap (K := k) q hq) := by
  intro f g h
  ext c
  obtain ⟨p, hp⟩ := hs c
  have hz : splitAlgebraMap q hq (f - g) = 0 := by rw [map_sub, h, sub_self]
  have hm : splitAlgebraMap q hq (f - g) ∈ p.asIdeal := by rw [hz]; exact p.asIdeal.zero_mem
  have he := (splitAlgebraMap_mem_prime q hq p (f - g)).mp hm
  rw [hp] at he
  exact sub_eq_zero.mp he

end Field
end FiniteComponentIdempotents
end LocalDensityMass
