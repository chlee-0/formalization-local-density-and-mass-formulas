import Mathlib.RingTheory.TensorProduct.Quotient

/-! The whole invariant quotient associated with a fixed idempotent. -/

noncomputable section

namespace LocalDensityMass.BasedLattice

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
  (f : R →ₐ[k] R) (g : S →ₐ[k] S) (q : R →ₐ[k] S)
  (hcomm : g.comp q = q.comp f)
  (e : R) (he : IsIdempotentElem e) (hfixed : f e = e)
  (hker : RingHom.ker q.toRingHom = Ideal.span {1 - e})

local notation "fixedSource" => AlgHom.equalizer f (AlgHom.id k R)
local notation "fixedTarget" => AlgHom.equalizer g (AlgHom.id k S)

private def fixedIdempotent : fixedSource :=
  ⟨e, (AlgHom.mem_equalizer f (AlgHom.id k R) e).mpr hfixed⟩

private def fixedIdempotentQuotientMap : fixedSource →ₐ[k] fixedTarget :=
  AlgHom.codRestrict (q.comp (fixedSource).val) (fixedTarget) (by
    intro x
    apply (AlgHom.mem_equalizer g (AlgHom.id k S) _).mpr
    change g (q (x : R)) = q (x : R)
    have hx : f (x : R) = (x : R) :=
      (AlgHom.mem_equalizer f (AlgHom.id k R) _).mp x.property
    exact (AlgHom.congr_fun hcomm x).trans (congrArg q hx))

include he in
private theorem fixedIdempotent_mul_eq_zero {x : R} (hx : x ∈ Ideal.span {1 - e}) :
    e * x = 0 := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
  rw [ha, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]

include he hfixed hker in
private theorem fixedIdempotentQuotientMap_surjective (hq : Function.Surjective q) :
    Function.Surjective (fixedIdempotentQuotientMap f g q hcomm) := by
  intro y
  obtain ⟨x, hx⟩ := hq (y : S)
  have hcommx : g (q x) = q (f x) := AlgHom.congr_fun hcomm x
  have hy : g (y : S) = (y : S) :=
    (AlgHom.mem_equalizer g (AlgHom.id k S) _).mp y.property
  have hqdiff : q (f x - x) = 0 := by
    rw [map_sub, ← hcommx, hx, hy, sub_self]
  have hdiff : f x - x ∈ RingHom.ker q.toRingHom := hqdiff
  rw [hker] at hdiff
  have hfixedEx : f (e * x) = e * x := by
    rw [map_mul, hfixed]
    exact sub_eq_zero.mp (by
      simpa only [mul_sub] using fixedIdempotent_mul_eq_zero e he hdiff)
  have heCompl : q (1 - e) = 0 := by
    change 1 - e ∈ RingHom.ker q.toRingHom
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hqe : q e = 1 := by
    rw [map_sub, map_one] at heCompl
    exact (sub_eq_zero.mp heCompl).symm
  refine ⟨⟨e * x, (AlgHom.mem_equalizer f (AlgHom.id k R) _).mpr hfixedEx⟩, Subtype.ext ?_⟩
  change q (e * x) = (y : S)
  rw [map_mul, hqe, one_mul, hx]

include he hker in
private theorem fixedIdempotentQuotientMap_ker :
    RingHom.ker (fixedIdempotentQuotientMap f g q hcomm).toRingHom =
      Ideal.span {1 - fixedIdempotent f e hfixed} := by
  apply le_antisymm
  · intro x hx
    change fixedIdempotentQuotientMap f g q hcomm x = 0 at hx
    have hx0 : q (x : R) = 0 := congrArg Subtype.val hx
    have hxSpan : (x : R) ∈ RingHom.ker q.toRingHom := hx0
    rw [hker] at hxSpan
    have hmul : (1 - fixedIdempotent f e hfixed) * x = x := by
      apply Subtype.ext
      change (1 - e) * (x : R) = (x : R)
      rw [sub_mul, one_mul, fixedIdempotent_mul_eq_zero e he hxSpan, sub_zero]
    rw [← hmul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change fixedIdempotentQuotientMap f g q hcomm (1 - fixedIdempotent f e hfixed) = 0
    apply Subtype.ext
    change q (1 - e) = 0
    change 1 - e ∈ RingHom.ker q.toRingHom
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)

/-- The invariant quotient is cut out by the entire ideal of the fixed
complement in the invariant ring. -/
def twistFixedIdempotentQuotientEquiv (hq : Function.Surjective q) :
    (fixedSource ⧸ Ideal.span {1 - fixedIdempotent f e hfixed}) ≃ₐ[k] fixedTarget :=
  (Ideal.quotientEquivAlgOfEq k (fixedIdempotentQuotientMap_ker f g q hcomm e he hfixed hker).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (f := fixedIdempotentQuotientMap f g q hcomm)
      (fixedIdempotentQuotientMap_surjective f g q hcomm e he hfixed hker hq))

theorem twistFixedIdempotentQuotientEquiv_mk (hq : Function.Surjective q) (x : fixedSource) :
    ((twistFixedIdempotentQuotientEquiv f g q hcomm e he hfixed hker hq
      (Ideal.Quotient.mk _ x)) : S) = q (x : R) := by
  simp only [twistFixedIdempotentQuotientEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk] <;> rfl

end LocalDensityMass.BasedLattice
