import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedIdentitySelector
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The descended identity-complement quotient as a subscheme of Pκ. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u

private theorem idempotentQuotientPoint_iff
    {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (p : R) (S : Type u) [CommRing S] [Algebra K S] (f : R →ₐ[K] S) :
    (∃! g : (R ⧸ Ideal.span {1 - p}) →ₐ[K] S,
      g.comp (Ideal.Quotient.mkₐ K (Ideal.span {1 - p})) = f) ↔ f p = 1 := by
  let I := Ideal.span ({1 - p} : Set R)
  let q := Ideal.Quotient.mkₐ K I
  change (∃! g : (R ⧸ I) →ₐ[K] S, g.comp q = f) ↔ f p = 1
  constructor
  · rintro ⟨g, hg, _⟩
    have hq : q (1 - p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hz : f (1 - p) = 0 := by
      rw [← hg, AlgHom.comp_apply, hq, map_zero]
    exact (sub_eq_zero.mp (by simpa only [map_sub, map_one] using hz)).symm
  · intro hp
    have hz : f (1 - p) = 0 := by rw [map_sub, map_one, hp, sub_self]
    have hmem : 1 - p ∈ RingHom.ker f.toRingHom := RingHom.mem_ker.mpr hz
    have hle : I ≤ RingHom.ker f.toRingHom :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    let g := Ideal.Quotient.liftₐ I f (fun x hx => RingHom.mem_ker.mp (hle hx))
    have hg : g.comp q = f := Ideal.Quotient.liftₐ_comp _ _ _
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
    exact DFunLike.congr_fun (hg'.trans hg.symm) x

private theorem idempotentQuotient_immersions
    {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (p : R) (hp : IsIdempotentElem p) :
    let i := affineMap (Ideal.Quotient.mkₐ K (Ideal.span {1 - p}))
    IsOpenImmersion i.left ∧ IsClosedImmersion i.left := by
  let I := Ideal.span ({1 - p} : Set R)
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  change IsOpenImmersion (Spec.map q) ∧ IsClosedImmersion (Spec.map q)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  exact ⟨(isOpenImmersion_SpecMap_iff_of_surjective q hq).mpr
    ⟨1 - p, hp.one_sub, Ideal.mk_ker⟩, IsClosedImmersion.spec_of_surjective q hq⟩

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

set_option maxHeartbeats 600000 in
private def twistRestrictedTorsorInclusionBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  let P := κ ⊗[A] latticeTwistDescendedRing D L t m τ
  letI : CommRing P := Algebra.TensorProduct.instCommRing
  letI : Algebra κ P := Algebra.TensorProduct.leftAlgebra
  let p := @twistDescendedIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let hp := @twistDescendedIdentityIdempotentIdem A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let e : P := p hm hR
    let q := Ideal.Quotient.mkₐ κ (Ideal.span {1 - e})
    PProd.mk (affineMap q) (PProd.mk (idempotentQuotient_immersions (K := κ) e (hp hm hR))
      (idempotentQuotientPoint_iff (K := κ) e))

/-- The inclusion into Pκ given by the whole complement quotient. -/
def twistRestrictedTorsorInclusion :=
  let binding := @twistRestrictedTorsorInclusionBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).1

/-- The inclusion is both an open and a closed immersion. -/
def twistRestrictedTorsorInclusionImmersions :=
  let binding := @twistRestrictedTorsorInclusionBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2.1

/-- An affine point factors uniquely through the whole complement
quotient exactly when the descended selector evaluates to one. -/
def twistRestrictedTorsorInclusionPointIff :=
  let binding := @twistRestrictedTorsorInclusionBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2.2

end LocalDensityMass.BasedLattice
