import LocalDensityMass.Foundations.LocalFields.LocalEtaleNorm
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleDecomposition
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Smooth.Fiber

/-! The converse canonical integer-ring comparison for finite dyadic field towers.
Ramification is measured on the maximal ideals of the spectral-norm integers. -/
noncomputable section
namespace LocalDensityMass.UnramifiedField
open IsLocalRing Polynomial

/-- The current primed API is the ideal-power index under the same scalar map. -/
theorem ramificationIndex_definition {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) (P : Ideal S) :
    Ideal.ramificationIdx' p P = sSup {m : ℕ | p.map (algebraMap R S) ≤ P ^ m} := rfl

/-- Index one is exactly the maximal-ideal equation for a local map into a DVR. -/
theorem map_maximalIdeal_eq_of_index_one {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)]
    (he : Ideal.ramificationIdx' (maximalIdeal R) (maximalIdeal S) = 1) :
    (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
  have hm : (maximalIdeal R).map (algebraMap R S) ≤ maximalIdeal S :=
    ((local_hom_TFAE (algebraMap R S)).out 1 3 rfl rfl).mp inferInstance
  have hn : ¬(maximalIdeal R).map (algebraMap R S) ≤ maximalIdeal S ^ 2 := by
    rw [← Ideal.ramificationIdx'_ne_one_iff hm]
    exact not_ne_iff.mpr he
  obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr hm
  have ht : a = ⊤ := by
    by_contra h
    apply hn
    rw [ha, pow_two]
    exact Ideal.mul_mono_right (le_maximalIdeal h)
  simpa [ht] using ha

section Tower
variable (F E : Type*) [Field F] [Field E]
variable [Algebra ℚ_[2] F] [Algebra ℚ_[2] E] [Algebra F E]
variable [IsScalarTower ℚ_[2] F E]
variable [FiniteDimensional ℚ_[2] F] [FiniteDimensional ℚ_[2] E]
local notation "A" => FiniteExtension.Integers F
local notation "O" => FiniteExtension.Integers E
local instance (priority := 100) fieldIntegerAlgebra : Algebra A E :=
  ((algebraMap F E).comp ((FiniteExtension.Integers F).subtype)).toAlgebra
local instance (priority := 2000) : SMul A E := Algebra.toSMul
local instance : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance integerAlgebra : Algebra A O := LocalEtaleNorm.integerScalarAlgebra (F := F) (E := E)
local instance (priority := 2000) : SMul A O := Algebra.toSMul
local instance : IsScalarTower A O E := LocalEtaleNorm.integerScalarTower (F := F) (E := E)
local instance : IsDiscreteValuationRing A := (FiniteExtension.integer_facts F).2.1
local instance : IsDiscreteValuationRing O := (FiniteExtension.integer_facts E).2.1
local instance : IsFractionRing A F := FiniteExtension.integer_fractionRing F
local instance : CharZero F := FiniteExtension.charZero F

/-- Spectral-norm integrality is witnessed by a monic polynomial over the base integers. -/
theorem integral_of_norm_le_one {x : E} (hx : spectralNorm ℚ_[2] E x ≤ 1) : IsIntegral A x := by
  letI := FiniteExtension.normedFieldStructure F
  let p := (minpoly ℚ_[2] x).map (algebraMap ℚ_[2] F)
  have hm : (minpoly ℚ_[2] x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hc := (spectralValue_le_one_iff hm).mp hx
  have hl : p ∈ Polynomial.lifts (algebraMap A F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨algebraMap ℚ_[2] F ((minpoly ℚ_[2] x).coeff n), ?_⟩, ?_⟩
    · apply (FiniteExtension.integer_mem_iff F _).mpr
      exact (FiniteExtension.norm_algebraMap F _).le.trans (hc n)
    · simp only [p, Polynomial.coeff_map]
      rfl
  obtain ⟨q, hq, _, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hm.map _)
  refine ⟨q, hqm, ?_⟩
  have hp : aeval x p = 0 := by
    simp [p, aeval_map_algebraMap, minpoly.aeval]
  change aeval x q = 0
  simpa only [← hq, aeval_map_algebraMap] using hp

/-- The canonical norm-integer criterion equals integrality over the base integers. -/
theorem integral_iff_norm_le_one (x : E) :
    IsIntegral A x ↔ spectralNorm ℚ_[2] E x ≤ 1 :=
  ⟨LocalEtaleNorm.norm_le_one_of_integral, integral_of_norm_le_one F E⟩

/-- The literal target integer ring is the integral closure in the given field extension. -/
theorem integerIntegralClosure : IsIntegralClosure O A E := by
  constructor
  · exact Subtype.val_injective
  · intro x
    rw [integral_iff_norm_le_one F E]
    constructor
    · intro hx
      exact ⟨⟨x, (FiniteExtension.integer_mem_iff E x).mpr hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (FiniteExtension.integer_mem_iff E y).mp y.2

/-- Every finite dyadic field tower has module-finite canonical integers. -/
theorem integerFinite : Module.Finite A O := by
  letI : FiniteDimensional F E := FiniteDimensional.right ℚ_[2] F E
  letI : IsIntegralClosure O A E := integerIntegralClosure F E
  exact IsIntegralClosure.finite A F E O

/-- Cancellation on the canonical integer ring is derived from the field tower. -/
theorem integerTorsionFree : Module.IsTorsionFree A O := by
  letI : IsIntegralClosure O A E := integerIntegralClosure F E
  letI : Module.IsTorsionFree A E := .trans_faithfulSMul A F E
  exact IsIntegralClosure.isTorsionFree A E

/-- Integrality and the literal injective scalar action derive the local scalar map. -/
theorem integerLocalHom : IsLocalHom (algebraMap A O) := by
  letI := integerFinite F E
  letI := integerTorsionFree F E
  letI : Module.Free A O := Module.free_of_finite_type_torsion_free'
  infer_instance

/-- Index one gives the maximal-ideal equation for the canonical integer rings. -/
theorem integer_maximalIdeal_map (he :
    Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal O) = 1) :
    (maximalIdeal A).map (algebraMap A O) = maximalIdeal O := by
  letI := integerLocalHom F E
  exact map_maximalIdeal_eq_of_index_one he

/-- Ramification index one makes the canonical integer extension finite étale. -/
theorem integerEtale_of_index_one (he :
    Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal O) = 1) :
    Algebra.Etale A O := by
  letI := integerFinite F E
  letI := integerTorsionFree F E
  letI := integerLocalHom F E
  letI : Finite (ResidueField A) := (FiniteExtension.integer_facts F).2.2
  letI : Algebra.FormallyUnramified A O :=
    .of_map_maximalIdeal (integer_maximalIdeal_map F E he)
  letI : Algebra.FiniteType A O := Module.Finite.finiteType O
  letI : Algebra.FinitePresentation A O := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Conversely, finite étaleness forces index one; finiteness is internally derived. -/
theorem integer_index_one_of_etale [Algebra.Etale A O] :
    Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal O) = 1 := by
  letI := integerFinite F E
  letI := integerLocalHom F E
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := O)
  have hs : Ideal.ramificationIdx' (maximalIdeal A)
      ((maximalIdeal A).map (algebraMap A O)) = 1 := by
    apply Ideal.ramificationIdx'_map_self_eq_one
    · rw [hm]; exact (maximalIdeal.isMaximal O).ne_top
    · rw [hm]
      exact fun h => IsDiscreteValuationRing.not_isField O
        (isField_iff_maximalIdeal_eq.mpr h)
  exact (congrArg (fun J : Ideal O => Ideal.ramificationIdx' (maximalIdeal A) J = 1) hm).mp hs

/-- Finite unramified dyadic fields and finite étale canonical integers have the same criterion. -/
theorem integer_etale_iff_index_one :
    Algebra.Etale A O ↔
      Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal O) = 1 :=
  ⟨fun h => @integer_index_one_of_etale F E _ _ _ _ _ _ _ _ h,
    integerEtale_of_index_one F E⟩

end Tower
section Family
universe u
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local notation "A₀" => FiniteExtension.Integers F
local instance : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
local instance : IsFractionRing A₀ F := FiniteExtension.integer_fractionRing F
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) (FiniteExtension.Integers F))
variable (K : Type u) [Field K] [Algebra (FiniteExtension.Integers F) K]
open NaiveOrthogonal.FlatGroup

/-- Field-extension reductions, with canonical integers and ideal index one. -/
def FieldReduction (p : Point H F K) : Prop :=
  ∃ (E : Type u) (field : Field E) (dyadic : Algebra ℚ_[2] E)
    (finite : FiniteDimensional ℚ_[2] E) (algebra : Algebra F E)
    (tower : IsScalarTower ℚ_[2] F E),
    letI := field; letI := dyadic; letI := finite; letI := algebra; letI := tower
    letI := integerAlgebra F E
    letI : IsDiscreteValuationRing (FiniteExtension.Integers E) := (FiniteExtension.integer_facts E).2.1
    ∃ (ρ : FiniteExtension.Integers E →ₐ[A₀] K) (g : Point H F (FiniteExtension.Integers E)),
      Ideal.ramificationIdx'
        (maximalIdeal A₀) (maximalIdeal (FiniteExtension.Integers E)) = 1 ∧
      Point.map H F ρ g = p

/-- The converse integer-ring theorem puts every unramified field reduction in the full algebra family. -/
theorem fieldReduction_mem {p : Point H F K} (hp : FieldReduction F H K p) :
    p ∈ EtaleReduction.subgroup H F K := by
  obtain ⟨E, field, dyadic, finite, algebra, tower, ρ, g, he, hg⟩ := hp
  letI := field; letI := dyadic; letI := finite; letI := algebra; letI := tower
  letI := integerAlgebra F E
  letI : Module.Finite A₀ (FiniteExtension.Integers E) := integerFinite F E
  letI : Algebra.Etale A₀ (FiniteExtension.Integers E) := integerEtale_of_index_one F E he
  exact ⟨⟨FiniteExtension.Integers E, inferInstance, inferInstance, inferInstance,
    inferInstance, ρ, g⟩, hg⟩

/-- A local algebra lift gives a canonical unramified field lift, preserving h coordinates. -/
theorem localLift_fieldReduction (x : EtaleReduction.Lift H F K) (hx : IsLocalRing x.«O») :
    FieldReduction F H K (x.reduce H F) := by
  letI := hx
  letI : IsDomain x.«O» := LocalEtaleResidue.localDomain («A» := A₀)
  let E := FractionRing x.«O»
  letI := LocalEtaleFraction.fractionAlgebra («A» := A₀) («O» := x.«O») F
  letI := LocalEtaleFraction.dyadicAlgebra («A» := A₀) («O» := x.«O») F
  letI := LocalEtaleFraction.dyadicFinite («A» := A₀) («O» := x.«O») F
  letI := LocalEtaleFraction.dyadicTower («A» := A₀) («O» := x.«O») F
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  letI : Algebra A₀ E := OreLocalization.instAlgebra
  letI : SMul A₀ E := Algebra.toSMul
  letI := LocalEtaleFraction.fractionTower («A» := A₀) («O» := x.«O») F
  letI := LocalEtaleNorm.integerScalarAlgebra (F := F) (E := E)
  let er := @AlgEquiv.toRingEquiv _ _ _ _ _ _ _ _
    (LocalEtaleNorm.integerEquiv F («O» := x.«O»))
  letI := integerAlgebra F E
  let e : x.«O» ≃ₐ[A₀] FiniteExtension.Integers E :=
    { er with
      commutes' := fun a => Subtype.ext (by
        change algebraMap x.«O» E (algebraMap A₀ x.«O» a) = algebraMap F E (a : F)
        exact (LocalEtaleFraction.fraction_algebraMap («A» := A₀) («O» := x.«O») F a).symm) }
  letI : Algebra.Etale A₀ (FiniteExtension.Integers E) := Algebra.Etale.of_equiv e
  refine ⟨x.reduction.comp e.symm.toAlgHom, Point.map H F e.toAlgHom x.point,
    integer_index_one_of_etale F E, ?_⟩
  apply Point.ext H F
  ext r
  change x.reduction (e.symm (e (x.point.coordinates r))) = x.reduction (x.point.coordinates r)
  rw [e.symm_apply_apply]

/-- The full finite étale algebra reduction family equals the manuscript's unramified field family. -/
theorem mem_subgroup_iff_fieldReduction (p : Point H F K) :
    p ∈ EtaleReduction.subgroup H F K ↔ FieldReduction F H K p := by
  constructor
  · intro hp
    obtain ⟨x, hx, hxp⟩ := (FiniteEtaleDecomposition.lattice_mem_subgroup_iff_local F H K p).mp hp
    rw [← hxp]
    exact localLift_fieldReduction F H K x hx
  · exact fieldReduction_mem F H K
end Family

section Residue
universe u
variable (F E : Type u) [Field F] [Field E]
variable [Algebra ℚ_[2] F] [Algebra ℚ_[2] E] [Algebra F E]
variable [IsScalarTower ℚ_[2] F E]
variable [FiniteDimensional ℚ_[2] F] [FiniteDimensional ℚ_[2] E]
local instance : Algebra (FiniteExtension.Integers F) (FiniteExtension.Integers E) := integerAlgebra F E
local instance : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
local instance : IsDiscreteValuationRing (FiniteExtension.Integers E) := (FiniteExtension.integer_facts E).2.1
variable (K : Type u) [Field K] [Algebra (FiniteExtension.Integers F) K]
variable (he : Ideal.ramificationIdx'
  (maximalIdeal (FiniteExtension.Integers F)) (maximalIdeal (FiniteExtension.Integers E)) = 1)
variable (π : FiniteExtension.Integers F) (hπ : Irreducible π)
variable (hz : algebraMap (FiniteExtension.Integers F) K π = 0)
variable (ρ : FiniteExtension.Integers E →ₐ[FiniteExtension.Integers F] K)

include he hπ hz

/-- A residue-field evaluation on a canonical unramified extension has the exact uniformizer kernel. -/
theorem field_reduction_kernel : RingHom.ker ρ.toRingHom =
    Ideal.span {algebraMap (FiniteExtension.Integers F) (FiniteExtension.Integers E) π} := by
  letI := integerFinite F E
  letI := integerEtale_of_index_one F E he
  exact LocalEtaleResidue.reduction_kernel π hπ.maximalIdeal_eq hz ρ

/-- Such evaluations are precisely unique injective embeddings of the canonical target residue. -/
theorem field_reduction_residue_factorization :
    ∃! σ : FiniteExtension.Residue E →+* K,
      σ.comp (residue (FiniteExtension.Integers E)) = ρ.toRingHom := by
  letI := integerFinite F E
  letI := integerEtale_of_index_one F E he
  refine ⟨LocalEtaleResidue.residueEmbedding π hπ.maximalIdeal_eq hz ρ, rfl, ?_⟩
  intro σ hσ
  exact LocalEtaleResidue.residueEmbedding_unique π hπ.maximalIdeal_eq hz ρ σ hσ
end Residue

end LocalDensityMass.UnramifiedField
