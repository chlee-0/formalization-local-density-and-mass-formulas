import LocalDensityMass.Foundations.OrthogonalGroups.IntrinsicRadical

/-! Nonradical residual isotropy, before integral root lifting.
Finite residue supplies square roots; no Hensel or completeness premise occurs.
-/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (Q : QuadraticForm K V)

/-- Over a finite characteristic-two field, an anisotropic form has rank at most two.
The kernel of pairing with a nonzero vector is a line: a square root cancels
any orthogonal vector's norm. This does not assume a nondegenerate polar. -/
theorem anisotropic_finrank_le_two (hQ : Q.Anisotropic) :
    Module.finrank K V ≤ 2 := by
  classical
  by_cases hz : Module.finrank K V = 0
  · omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hz)
  have hqv : Q v ≠ 0 := fun h => hv (hQ v h)
  let f : V →ₗ[K] K := Q.polarBilin v
  have hvm : v ∈ LinearMap.ker f := LinearMap.mem_ker.mpr (polar_isAlt Q v)
  have hk : Module.finrank K (LinearMap.ker f) ≤ 1 := by
    apply finrank_le_one_iff.mpr
    refine ⟨⟨v,hvm⟩,fun y => ?_⟩
    obtain ⟨t,ht⟩ := isSquare_of_charTwo' (Q y / Q v)
    have hmul : t^2*Q v = Q y :=
      ((div_eq_iff hqv).mp (by simpa [pow_two] using ht)).symm
    have hzero : Q ((y : V)-t • v) = 0 := by
      rw [sub_eq_add_neg,QuadraticMap.map_add Q,Q.map_neg,Q.map_smul]
      have hp : QuadraticMap.polar Q (y : V) (-(t • v)) = 0 := by
        rw [QuadraticMap.polar_comm,Q.polar_neg_left,Q.polar_smul_left]
        exact neg_eq_zero.mpr (by rw [show QuadraticMap.polar Q v y = 0 from y.property]; simp)
      rw [hp]
      change Q y+(t*t)*Q v+0=0
      rw [← pow_two,hmul,add_zero,← two_mul]
      have ht : (2 : K)=0 := by exact_mod_cast CharP.cast_eq_zero K 2
      rw [ht,zero_mul]
    have he := sub_eq_zero.mp (hQ _ hzero)
    exact ⟨t,Subtype.ext he.symm⟩
  have hr : Module.finrank K (LinearMap.range f) ≤ 1 := by
    simpa using (Submodule.finrank_le (LinearMap.range f))
  have hd := f.finrank_range_add_finrank_ker
  omega

/-- Every form of rank at least three over finite characteristic two is isotropic. -/
theorem exists_isotropic_of_finrank_ge_three (h : 3 ≤ Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  apply Q.not_anisotropic_iff_exists.mp
  intro ha
  have := anisotropic_finrank_le_two Q ha
  omega

/-- A three-dimensional residual space with zero quadratic radical contains an
isotropic vector with a nonzero polar pairing. -/
theorem exists_nonradical_isotropic_of_finrank_ge_three (hQ : radical Q = ⊥)
    (h : 3 ≤ Module.finrank K V) :
    ∃ v w : V, Q v = 0 ∧ QuadraticMap.polar Q v w ≠ 0 := by
  obtain ⟨v, hv, hq⟩ := exists_isotropic_of_finrank_ge_three Q h
  have hw : ∃ w : V, QuadraticMap.polar Q v w ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have hv' : v ∈ radical Q := ⟨hq, hnone⟩
    rw [hQ] at hv'
    exact hv hv'
  obtain ⟨w, hw⟩ := hw
  exact ⟨v, w, hq, hw⟩

/-- A zero quadratic radical and rank at least four give a nonradical isotropic
vector. The polar may have a one-dimensional kernel. -/
theorem exists_nonradical_isotropic (hQ : radical Q = ⊥)
    (h : 4 ≤ Module.finrank K V) :
    ∃ v w : V, Q v = 0 ∧ QuadraticMap.polar Q v w ≠ 0 := by
  classical
  obtain ⟨C,hC⟩ := (polarRadical Q).exists_isCompl
  have hd := Submodule.finrank_add_eq_of_isCompl hC
  have hk := polarRadical_finrank_le_one Q hQ
  have hc : 3 ≤ Module.finrank K C := by omega
  obtain ⟨v,hv,hq⟩ := exists_isotropic_of_finrank_ge_three (Q.comp C.subtype) hc
  have hn : (v : V) ∉ polarRadical Q := by
    intro hm
    have hz : (v : V)=0 := (Submodule.disjoint_def.mp hC.disjoint) _ hm v.property
    exact hv (Subtype.ext hz)
  have hp : ∃ w : V, QuadraticMap.polar Q v w ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    exact hn (LinearMap.mem_ker.mpr (LinearMap.ext hnone))
  obtain ⟨w,hw⟩ := hp
  exact ⟨v,w,hq,hw⟩

end LocalDensityMass.Quadratic

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- B_0 lifts of a nonradical isotropic residue vector and a pairing partner.
The quadratic value is Q/2, so its residue vanishes precisely one layer deeper.
No integral isotropic vector or root-lifting certificate is asserted. -/
private theorem residualIsotropicPair_lift
    (h : letI := L.residualModule D 0
      ∃ v w : L.Residual D 0, L.residualQuadratic D 0 v = 0 ∧
        QuadraticMap.polar (L.residualQuadratic D 0) v w ≠ 0) :
    ∃ v w : L.normLattice D.uniformizer 0,
      D.uniformizer ∣ L.integralQValue D.uniformizer 0 v ∧ IsUnit (L.h v w) := by
  letI := L.residualModule D 0
  obtain ⟨v,w,hv,hw⟩ := h
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) v
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) w
  refine ⟨x,y,?_,?_⟩
  · rw [L.residualQuadratic_mk] at hv
    exact Ideal.mem_span_singleton.mp (D.reduction_kernel ▸ hv)
  · rw [← IsLocalRing.notMem_maximalIdeal,D.uniformizer_irreducible.maximalIdeal_eq,
      Ideal.mem_span_singleton]
    intro hh
    apply hw
    exact (L.residualQuadratic_polar_mk_eq_zero_iff D 0 x y).mpr (by simpa using hh)

theorem exists_residualIsotropicPair_of_residualDimension_ge_three
    (hd : 3 ≤ L.residualDimension D 0) :
    ∃ v w : L.normLattice D.uniformizer 0,
      D.uniformizer ∣ L.integralQValue D.uniformizer 0 v ∧ IsUnit (L.h v w) := by
  letI := L.residualModule D 0
  letI := L.residual_finiteDimensional D 0
  exact L.residualIsotropicPair_lift D (Quadratic.exists_nonradical_isotropic_of_finrank_ge_three
    (L.residualQuadratic D 0) (L.residual_quadratic_radical_eq_bot D 0) hd)

/-- The four-dimensional specialization for the scale-zero norm lattice. -/
theorem exists_residualIsotropicPair (hd : 4 ≤ L.residualDimension D 0) :
    ∃ v w : L.normLattice D.uniformizer 0,
      D.uniformizer ∣ L.integralQValue D.uniformizer 0 v ∧ IsUnit (L.h v w) := by
  letI := L.residualModule D 0
  letI := L.residual_finiteDimensional D 0
  exact L.residualIsotropicPair_lift D (Quadratic.exists_nonradical_isotropic
    (L.residualQuadratic D 0) (L.residual_quadratic_radical_eq_bot D 0) hd)

/-- Source unimodularity and the low odd-gap invariants give the residue
input to hyperbolic lifting in every rank at least six. -/
theorem exists_residualIsotropicPair_of_rank_ge_six
    (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : 6 ≤ n) :
    ∃ v w : L.normLattice D.uniformizer 0,
      D.uniformizer ∣ L.integralQValue D.uniformizer 0 v ∧ IsUnit (L.h v w) := by
  have hi := L.unimodular_noVertex D hM hω ho
  have hr := hM.jordanRank L D
  have hocc : 0 ∈ L.jordanScales D := (L.mem_jordanScales D 0).mpr (by rw [hr]; omega)
  have hs : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible 0 := by
    rw [L.unimodular_radicalNormExponent D hM]; omega
  have hd := L.strictNormImage_residualDimension_alternatives D 0 hi hocc (by simpa using hν) hs
  rw [hr] at hd
  exact L.exists_residualIsotropicPair D (by omega)

end LocalDensityMass.BasedLattice
