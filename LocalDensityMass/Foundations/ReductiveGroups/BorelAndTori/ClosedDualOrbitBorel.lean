import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacy
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.DualWeightProjection
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacySupport
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.SolvableSubgroup

/-! A Borel containing the chosen torus in the whole stabilizer of a closed dual line. -/

noncomputable section

open CategoryTheory WithConv TauCeti TauCeti.Comodule TauCeti.HopfIdeal
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ClosedDualOrbitBorel

open DualWeightProjection ExtremalWeightComponents

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M]

/-- The restricted weight equation gives containment in the whole line
stabilizer, by vanishing of the line-quotient matrix coefficients. -/
theorem stabilizerHopfIdeal_span_le_torus_of_weight {X : Type u} [CommGroup X]
    (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π) (i : X)
    (v : M) (hv : v ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom i) :
    (k ∙ v).stabilizerHopfIdeal G ≤ HopfIdeal.kerOfSurjective π hπ := by
  apply (Submodule.stabilizerHopfIdeal_le_iff _ _).mpr
  intro ψ w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  let f := π.toCoalgHom.toLinearMap.comp
    (Comodule.matrixCoefficientLinear (C := G) (ψ.comp (k ∙ v).mkQ))
  have hf : f v = 0 := by
    letI : Comodule k (MonoidAlgebra k X) M := Comodule.Corestrict π.toCoalgHom
    change π.toCoalgHom (Comodule.matrixCoefficient (C := G) (ψ.comp (k ∙ v).mkQ) v) = 0
    rw [← CoalgHom.matrixCoefficient_corestrict π.toCoalgHom (ψ.comp (k ∙ v).mkQ) v,
      Comodule.matrixCoefficient_def, Comodule.corestrict_coact_apply π.toCoalgHom v,
      DiagonalizableGroup.mem_weightSpace.mp hv]
    have hq : (k ∙ v).mkQ v = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self v)
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, hq, map_zero,
      LinearMap.id_apply, TensorProduct.zero_tmul]
  rw [HopfIdeal.mem_kerOfSurjective]
  change f (c • v) = 0
  rw [map_smul, hf, smul_zero]

/-- Find a Borel above the whole ideal `D` and below the specified candidate
by conjugating inside the quotient by `D`. -/
private theorem exists_borel_between_of_borel_above
    {D I B₀ : HopfIdeal k G} (hDI : D ≤ I) (hDB : D ≤ B₀)
    (hI : IsBorelCandidate k G I) (hB₀ : IsBorelOverAlgClosed k G B₀) :
    ∃ B' : HopfIdeal k G, IsBorelOverAlgClosed k G B' ∧ D ≤ B' ∧ B' ≤ I := by
  let Q := FiniteTypeCommHopfAlgCat.quotient G D
  let q : G ⟶ Q := FiniteTypeCommHopfAlgCat.mkQuotient G D
  let p : G →ₐc[k] Q := FiniteTypeCommHopfAlgCat.toBialgHom q
  have hp : Function.Surjective p := CommHopfAlgCat.mkQuotient_surjective G.obj D
  let BQ : HopfIdeal k Q := B₀.map p
  let IQ : HopfIdeal k Q := I.map p
  have hBQ : IsBorelOverAlgClosed k Q BQ := isBorelOverAlgClosed_map_of_le hB₀ hDB
  have hIpre : IQ.comapOfSurjective p hp = I := comapOfSurjective_map_mkBialgHom hDI
  have hBpre : BQ.comapOfSurjective p hp = B₀ := comapOfSurjective_map_mkBialgHom hDB
  have hIQ : IsBorelCandidate k Q IQ := by
    apply (isBorelCandidate_comapOfSurjective_iff q hp IQ).mp
    rw [hIpre]
    exact hI
  obtain ⟨J, hJle, hJmin⟩ := exists_minimal_isBorelCandidate_le Q hIQ
  have hJ : IsBorelOverAlgClosed k Q J :=
    (isBorelOverAlgClosed_iff k Q J).mpr ⟨inferInstance, hJmin⟩
  obtain ⟨g, hg⟩ := exists_conjugate_eq_comapOfSurjective BQ J p hp
    (isBorelOverAlgClosed_exists_conjugate_eq hBQ hJ)
  refine ⟨J.comapOfSurjective p hp, ?_, ?_, ?_⟩
  · rw [← hg, hBpre]
    exact hB₀.conjugate g
  · intro x hx
    rw [HopfIdeal.mem_comapOfSurjective]
    have hxzero : p x = 0 :=
      (FiniteTypeCommHopfAlgCat.mkQuotient_eq_zero_iff G D x).mpr hx
    rw [hxzero]
    exact HopfIdeal.mem_toIdeal.mp (Ideal.zero_mem _)
  · exact (comapOfSurjective_mono p hp hJle).trans hIpre.le

variable [Module.Finite k M]

/-- A closed orbit whose line is stabilized by a Borel candidate has an
ambient Borel containing that candidate inside its whole line stabilizer. -/
theorem exists_borel_between_of_closed_projectiveOrbit
    (B I : HopfIdeal k G) (hB : IsBorelOverAlgClosed k G B) (hI : IsBorelCandidate k G I)
    (v : M) (hv : Module.IsUnimodular k v)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) v hv)))
    (hDI : (k ∙ v).stabilizerHopfIdeal G ≤ I) :
    ∃ B' : HopfIdeal k G, IsBorelOverAlgClosed k G B' ∧
      (k ∙ v).stabilizerHopfIdeal G ≤ B' ∧ B' ≤ I := by
  let D := (k ∙ v).stabilizerHopfIdeal G
  obtain ⟨g, hg⟩ := isBorelCandidate_exists_conjugate_le (D := D)
    ((isBorelOverAlgClosed_iff k G B).mp hB).2.prop
    (fun J _ _ _ => exists_conjugate_le_of_isClosed_projectiveOrbit D J v hv hclosed
      (mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff v hv))
  have hDB : D ≤ B.conjugate g⁻¹ := by
    simpa using conjugate_mono g⁻¹ hg
  exact exists_borel_between_of_borel_above G hDI hDB hI (hB.conjugate g⁻¹)

attribute [local instance] TauCeti.Comodule.dual

/-- For the projected cyclic chart form with closed dual orbit, the
whole dual stabilizer contains a Borel containing the specified maximal torus. -/
theorem exists_borel_of_closed_projected_covector_orbit {X : Type u} [CommGroup X]
    (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus k G.obj (HopfIdeal.kerOfSurjective π hπ))
    (B : HopfIdeal k G) (hB : IsBorelOverAlgClosed k G B)
    (i : X) (θ : Module.Dual k M)
    (hψ : Module.IsUnimodular k (θ.comp (projection π.toCoalgHom i)))
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G)
      (θ.comp (projection π.toCoalgHom i)) hψ))) :
    ∃ B' : HopfIdeal k G, IsBorelOverAlgClosed k G B' ∧
      (k ∙ (θ.comp (projection π.toCoalgHom i))).stabilizerHopfIdeal G ≤ B' ∧
      B' ≤ HopfIdeal.kerOfSurjective π hπ := by
  have hweight := projection_mem_weightSpace π.toCoalgHom θ i⁻¹
  rw [projection_inv_dual π i θ] at hweight
  have hTor : IsBorelCandidate k G (HopfIdeal.kerOfSurjective π hπ) :=
    HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate
      ((HopfIdeal.isMaximalTorus_iff k G.obj _).mp hT).1
  exact exists_borel_between_of_closed_projectiveOrbit G B _ hB hTor
    (θ.comp (projection π.toCoalgHom i)) hψ hclosed
    (stabilizerHopfIdeal_span_le_torus_of_weight G π hπ i⁻¹ _ hweight)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ClosedDualOrbitBorel
