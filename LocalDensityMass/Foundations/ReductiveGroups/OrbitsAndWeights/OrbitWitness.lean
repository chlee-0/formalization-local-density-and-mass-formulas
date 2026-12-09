import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacySupport
import TauCeti.Algebra.AlgebraicGroup.Solvable.Derived.Series

/-! # The closed-orbit witnesses (background for Milne 17.61(a))

The closed-orbit argument gives the following witnesses.

* `isSolvable_points_of_forall_stabilizerHopfIdeal_eq_bot_of_isClosed`: the
  public TauCeti solvability criterion specialized to an irreducible spectrum.
* `exists_closedOrbit_of_not_isSolvable`: a group whose `K`-points are not solvable has a finite comodule `M`
  and a unimodular `m` whose projective orbit has closed range, with full line stabilizer
  `D = (k ∙ m).stabilizerHopfIdeal H ≠ ⊥`; a conjugate of `D` lies below EVERY reduced connected solvable
  closed subgroup and below EVERY Borel candidate.
* `exists_closedOrbit_of_not_geometricallySolvable`: the same for smooth geometrically connected `H` whose
  points are not geometrically solvable. Smoothness and geometric connectedness give irreducible spectrum.

No characteristic premise; no induction hypothesis. -/

open CategoryTheory AlgebraicGeometry WithConv TauCeti TauCeti.HopfIdeal TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.OrbitWitness

universe u w

section Solvability

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- If every closed projective orbit is trivial, the points form a solvable group
(TauCeti `ProjectiveOrbit/Solvability.lean`, first direction; with irreducible spectrum). -/
theorem isSolvable_points_of_forall_stabilizerHopfIdeal_eq_bot_of_isClosed
    [IrreducibleSpace (PrimeSpectrum H)]
    (horbit : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
      (m : M) (hm : Module.IsUnimodular k m),
      IsClosed (Set.range (projectiveOrbitMap (H := H) m hm)) →
        (k ∙ m).stabilizerHopfIdeal H = ⊥)
    (A : Type w) [CommRing A] [Algebra k A] :
    Group.IsSolvable (WithConv (H →ₐ[k] A)) :=
  TauCeti.Comodule.isSolvable_points_of_forall_stabilizerHopfIdeal_eq_bot_of_isClosed horbit A

end Solvability

section Witness

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The closed-orbit witnesses** of a group with non-solvable `K`-points: the finite comodule, the
unimodular vector with closed projective-orbit range, the full line stabilizer `D ≠ ⊥`, and conjugates of `D`
below every reduced connected solvable closed subgroup and below every Borel candidate. -/
theorem exists_closedOrbit_of_not_isSolvable [IrreducibleSpace (PrimeSpectrum H)]
    (hH : ¬ Group.IsSolvable (WithConv (H →ₐ[k] k))) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k H M) (_ : Module.Finite k M)
      (m : M) (hm : Module.IsUnimodular k m),
      IsClosed (Set.range (projectiveOrbitMap (H := H) m hm)) ∧
      (k ∙ m).stabilizerHopfIdeal H ≠ ⊥ ∧
      (∀ (I : HopfIdeal k H) [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)]
        [ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H I))]
        [Group.IsSolvable (WithConv ((FiniteTypeCommHopfAlgCat.quotient H I) →ₐ[k] k))],
        ∃ g : WithConv (H →ₐ[k] k), ((k ∙ m).stabilizerHopfIdeal H).conjugate g ≤ I) ∧
      (∀ J : HopfIdeal k H, IsBorelCandidate k H J →
        ∃ g : WithConv (H →ₐ[k] k), ((k ∙ m).stabilizerHopfIdeal H).conjugate g ≤ J) := by
  have h := mt
    (fun horbit ↦ isSolvable_points_of_forall_stabilizerHopfIdeal_eq_bot_of_isClosed
      (H := H) horbit k) hH
  simp only [not_forall] at h
  obtain ⟨M, _, _, _, _, m, hm, hclosed, hD⟩ := h
  have hconj : ∀ (I : HopfIdeal k H) [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)]
      [ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H I))]
      [Group.IsSolvable (WithConv ((FiniteTypeCommHopfAlgCat.quotient H I) →ₐ[k] k))],
      ∃ g : WithConv (H →ₐ[k] k), ((k ∙ m).stabilizerHopfIdeal H).conjugate g ≤ I :=
    fun I _ _ _ ↦ exists_conjugate_le_of_isClosed_projectiveOrbit _ I m hm hclosed
      (mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm)
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, m, hm, hclosed, hD, hconj,
    fun J hJ ↦ isBorelCandidate_exists_conjugate_le hJ fun I _ _ _ ↦ hconj I⟩

open geometricallySolvablePointsCommHopfAlgProperty in
/-- **The closed-orbit witnesses** for a smooth, geometrically connected `H` whose points are not
geometrically solvable. -/
theorem exists_closedOrbit_of_not_geometricallySolvable [Algebra.Smooth k H]
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (hns : ¬ geometricallySolvablePointsCommHopfAlgProperty k H.obj) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k H M) (_ : Module.Finite k M)
      (m : M) (hm : Module.IsUnimodular k m),
      IsClosed (Set.range (projectiveOrbitMap (H := H) m hm)) ∧
      (k ∙ m).stabilizerHopfIdeal H ≠ ⊥ ∧
      (∀ (I : HopfIdeal k H) [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)]
        [ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H I))]
        [Group.IsSolvable (WithConv ((FiniteTypeCommHopfAlgCat.quotient H I) →ₐ[k] k))],
        ∃ g : WithConv (H →ₐ[k] k), ((k ∙ m).stabilizerHopfIdeal H).conjugate g ≤ I) ∧
      (∀ J : HopfIdeal k H, IsBorelCandidate k H J →
        ∃ g : WithConv (H →ₐ[k] k), ((k ∙ m).stabilizerHopfIdeal H).conjugate g ≤ J) := by
  let _ : IsReduced H := isReduced_of_smooth k H
  let _ : IrreducibleSpace (PrimeSpectrum H) := hconn.irreducibleSpace k H.obj
  have hsolv : ¬ Group.IsSolvable (WithConv (H →ₐ[k] k)) := fun hsolv ↦ hns
    ((iff_exists_derivedSeriesDefiningIdeal_eq_augmentation H.obj).mpr
      (H.obj.isSolvable_points_iff_exists_derivedSeriesDefiningIdeal_eq_augmentation.mp hsolv))
  exact exists_closedOrbit_of_not_isSolvable hsolv

end Witness

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.OrbitWitness
