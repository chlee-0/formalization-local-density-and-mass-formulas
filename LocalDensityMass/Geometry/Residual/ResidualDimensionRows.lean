import LocalDensityMass.Foundations.OrthogonalGroups.RadicalNormCodimension
import LocalDensityMass.Geometry.Residual.ResidualPolarRank
import LocalDensityMass.Invariants.CanonicalParity

/-! First two dimension rows of Proposition 7.3 on the residual space. -/
noncomputable section
open Classical
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "π" => D.uniformizer
local instance dimensionRowsPairingModule : Module κ (L.PairingNondegenerateQuotient π i) :=
  L.pairingNondegenerateModule π i D.reduction D.reduction_kernel D.reduction_surjective
local instance dimensionRowsResidualModule : Module κ (L.Residual D i) := L.residualModule D i

private theorem residualPolar_rank_decomposition :
    ∃ rank polarKernel imageKernel : ℕ, Even rank ∧ polarKernel ≤ 1 ∧
      imageKernel ≤ L.normImageDefect D i ∧
      L.residualDimension D i = rank + polarKernel ∧
      L.jordanRank D i = rank + imageKernel + L.normImageDefect D i := by
  letI := L.pairingNondegenerate_finiteDimensional i D
  letI := L.residual_finiteDimensional D i
  letI := L.normImage_finiteDimensional D i
  let W := L.normImage D i
  let Q := L.residualQuadratic D i
  let B := L.pairingNondegenerateForm π i D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero
  let C := L.normImagePairing D i
  let r := Module.finrank κ (L.Residual D i ⧸ Q.polarBilin.ker)
  let p := Module.finrank κ (↥Q.polarBilin.ker)
  let c := Module.finrank κ (↥C.ker)
  have hsym : B.IsSymm := L.quotientPairing_symmetric π i D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero _ le_rfl _
  have hnd : B.Nondegenerate := L.pairingNondegenerateForm_nondegenerate π i D.reduction
    D.reduction_kernel D.reduction_surjective D.uniformizer_irreducible.ne_zero
  let kerInOrthogonal : ↥C.ker →ₗ[κ] ↥(B.orthogonal W) :=
    { toFun := fun x => ⟨x.val.val, by
        intro y hy
        rw [hsym.eq y x.val.val]
        exact LinearMap.congr_fun x.property ⟨y, hy⟩⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hι : Function.Injective kerInOrthogonal := by
    intro x y hxy
    have h := congrArg (fun z : B.orthogonal W => z.val) hxy
    exact Subtype.ext (Subtype.ext h)
  have hc : c ≤ Module.finrank κ (↥(B.orthogonal W)) :=
    LinearMap.finrank_le_finrank_of_injective hι
  have ho := B.finrank_orthogonal hnd W
  have hw := W.finrank_quotient_add_finrank
  have hq := Q.polarBilin.ker.finrank_quotient_add_finrank
  have hk := C.ker.finrank_quotient_add_finrank
  have hp := Quadratic.polarRadical_finrank_le_one Q (L.residual_quadratic_radical_eq_bot D i)
  have hr := (L.residualPolarQuotientEquivNormImage D i).finrank_eq
  obtain ⟨T, hT⟩ := Q.polarBilin.ker.exists_isCompl
  have heven := Alternating.even_finrank_of_isCompl_ker (Quadratic.polar_isAlt Q) hT.symm
  have hsplit := Submodule.finrank_add_eq_of_isCompl hT
  have hE := L.canonicalPairingQuotient_finrank i D
  have hμ := L.normImageDefect_eq_codim D i
  change r + p = L.residualDimension D i at hq
  change p ≤ 1 at hp
  change r = Module.finrank κ (L.NormImage D i ⧸ C.ker) at hr
  change Module.finrank κ (L.NormImage D i ⧸ C.ker) + c = Module.finrank κ W at hk
  have hsplit' : p + Module.finrank κ T = L.residualDimension D i := hsplit
  have hrT : r = Module.finrank κ T := by
    have ht : r + p = Module.finrank κ T + p := hq.trans (hsplit'.symm.trans (add_comm _ _))
    exact Nat.add_right_cancel ht
  have horth : Module.finrank κ (B.orthogonal W) = L.normImageDefect D i := by
    rw [ho, ← hw, Nat.add_sub_cancel]
    exact hμ.symm
  have htotal : L.normImageDefect D i + Module.finrank κ W = L.jordanRank D i := by
    rw [hμ, hw, hE]
  have heven' : Even r := hrT.symm ▸ heven
  have hc' : c ≤ L.normImageDefect D i := horth ▸ hc
  have hfinal : L.jordanRank D i = r + c + L.normImageDefect D i := by
    rw [← hr] at hk
    rw [← hk] at htotal
    exact htotal.symm.trans (add_comm _ _)
  exact ⟨r, p, c, heven', hp, hc', hq.symm, hfinal⟩

/-- The first source row even when the vertex condition holds. -/
theorem residualDimension_eq_of_normImageDefect_le_one [HenselianLocalRing A] (hμ : L.normImageDefect D i ≤ 1) :
    L.residualDimension D i =
      2 * ((L.jordanRank D i - L.normImageDefect D i) / 2) +
        if L.VertexCondition D i ∨ L.EdgeCondition D i then 1 else 0 := by
  obtain ⟨r, p, c, ⟨a, ha⟩, hp, hc, hd, hn⟩ := L.residualPolar_rank_decomposition D i
  by_cases hv : L.VertexCondition D i ∨ L.EdgeCondition D i
  · rw [ite_eq_left hv]
    obtain ⟨k, hk⟩ := (L.residualDimension_odd_iff_vertex_or_edge D i).mpr hv
    omega
  · rw [ite_eq_right hv]
    have ho : ¬Odd (L.residualDimension D i) :=
      fun h => hv ((L.residualDimension_odd_iff_vertex_or_edge D i).mp h)
    have hp0 : p = 0 := by
      by_contra hpne
      apply ho
      exact ⟨a, by omega⟩
    omega

/-- The odd-rank row for μ_i=2. -/
theorem residualDimension_eq_of_normImageDefect_two_odd (hμ : L.normImageDefect D i = 2)
    (hodd : Odd (L.jordanRank D i)) :
    L.residualDimension D i = L.jordanRank D i - 2 := by
  obtain ⟨r, p, c, ⟨a, ha⟩, hp, hc, hd, hn⟩ := L.residualPolar_rank_decomposition D i
  obtain ⟨k, hk⟩ := L.vertexCondition_residualDimension_odd D i
    (L.normImageDefect_eq_two_vertexCondition D i hμ)
  obtain ⟨b, hb⟩ := hodd
  omega


/-- The rank-two boundary of the even row has residual dimension one. -/
theorem residualDimension_eq_one_of_normImageDefect_two_rank_two
    (hμ : L.normImageDefect D i = 2) (hn : L.jordanRank D i = 2) :
    L.residualDimension D i = 1 := by
  obtain ⟨r, p, c, _, hp, _, hd, hdim⟩ := L.residualPolar_rank_decomposition D i
  obtain ⟨k, hk⟩ := L.vertexCondition_residualDimension_odd D i
    (L.normImageDefect_eq_two_vertexCondition D i hμ)
  omega

/-- The low-weight unimodular constituent of rank at least six has enough
residual rank for the Hensel lifting argument. -/
theorem residualDimension_ge_three_of_lowWeight
    (hM : L.IsModular π 0) (hn : 6 ≤ n)
    (hνω : L.canonicalNormExponent π D.uniformizer_irreducible 0 <
      L.canonicalWeightExponent π D.uniformizer_irreducible 0)
    (hω : L.canonicalWeightExponent π D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hp : (L.canonicalNormExponent π D.uniformizer_irreducible 0 +
      L.canonicalWeightExponent π D.uniformizer_irreducible 0) % 2 = 1) :
    3 ≤ L.residualDimension D 0 := by
  have hv : L.VertexCondition D 0 := by
    by_contra h
    have hν : L.canonicalNormExponent π D.uniformizer_irreducible 0 <
        D.ramificationIndex + 0 := by omega
    have hv := L.lowNorm_noVertex_gap_odd D 0 h hν
    have hw := L.noVertex_weight_lower_bound D 0 h
    omega
  obtain ⟨r, p, c, ⟨a, ha⟩, _, hc, hd, htotal⟩ := L.residualPolar_rank_decomposition D 0
  have hbound := L.normImageDefect_le_two D 0
  obtain ⟨k, hk⟩ := L.vertexCondition_residualDimension_odd D 0 hv
  rw [hM.jordanRank L D] at htotal
  omega

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

/-- In codimension at most one, the alternating rank bound fixes the first
row once the odd-dimension criterion has been established. -/
theorem residualDimension_eq_of_normImageDefect_le_one_of_odd_iff
    (hμ : L.normImageDefect D i ≤ 1) {P : Prop} [Decidable P]
    (hP : Odd (L.residualDimension D i) ↔ P) :
    L.residualDimension D i =
      2 * ((L.jordanRank D i - L.normImageDefect D i) / 2) + (if P then 1 else 0) := by
  obtain ⟨r, p, c, ⟨a, ha⟩, hp, hc, hd, hn⟩ := L.residualPolar_rank_decomposition D i
  by_cases h : P
  · rw [ite_eq_left h]
    obtain ⟨k, hk⟩ := hP.mpr h
    omega
  · rw [ite_eq_right h]
    have hp0 : p = 0 := by
      by_contra hpne
      exact h (hP.mp ⟨a, by omega⟩)
    omega

end LocalDensityMass.BasedLattice
