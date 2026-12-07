import LocalDensityMass.Foundations.LocalFields.LocalEtaleFraction
import Mathlib.RingTheory.Valuation.Integral

/-! Canonical spectral norms and the integer carrier of local finite
étale extensions of the canonical dyadic integer ring. -/
noncomputable section
namespace LocalDensityMass.LocalEtaleNorm

section DVRRange
variable {R E : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [NormedField E] [Algebra R E] [IsFractionRing R E]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R E] in
/-- A unit has norm one when all integral elements have norm at most one. -/
theorem norm_unit (hR : ∀ x : R, ‖algebraMap R E x‖ ≤ 1) (u : Rˣ) :
    ‖algebraMap R E (u : R)‖ = 1 := by
  apply le_antisymm (hR u)
  calc
    1 = ‖algebraMap R E (u : R)‖ * ‖algebraMap R E (↑(u⁻¹) : R)‖ := by
      rw [← norm_mul, ← map_mul]
      simp
    _ ≤ ‖algebraMap R E (u : R)‖ * 1 :=
      mul_le_mul_of_nonneg_left (hR ↑(u⁻¹)) (norm_nonneg _)
    _ = _ := mul_one _

/-- Integral unit bounds and a contracting uniformizer identify the integer carrier. -/
theorem norm_le_one_iff_range (hR : ∀ x : R, ‖algebraMap R E x‖ ≤ 1)
    (π : R) (hπ : Irreducible π) (hπnorm : ‖algebraMap R E π‖ < 1) (x : E) :
    ‖x‖ ≤ 1 ↔ ∃ y : R, algebraMap R E y = x := by
  constructor
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
    have hp0 : algebraMap R E π ≠ 0 :=
      by simpa only [map_zero] using (IsFractionRing.injective R E).ne hπ.ne_zero
    have hp : 0 < ‖algebraMap R E π‖ := norm_pos_iff.mpr hp0
    have hmn : n ≤ m := by
      rw [norm_div, map_mul, map_pow, map_mul, map_pow, norm_mul, norm_pow,
        norm_mul, norm_pow, norm_unit hR u, norm_unit hR v, one_mul, one_mul,
        div_le_one (pow_pos hp n)] at hx
      exact (pow_le_pow_iff_right_of_lt_one₀ hp hπnorm).mp hx
    refine ⟨↑u * ↑(v⁻¹) * π ^ (m - n), ?_⟩
    simp only [map_mul, map_pow]
    have hv0 : algebraMap R E (v : R) ≠ 0 := (v.isUnit.map (algebraMap R E)).ne_zero
    have huv : algebraMap R E (↑(v⁻¹) : R) = (algebraMap R E (v : R))⁻¹ := by
      exact (map_units_inv (algebraMap R E) v)
    rw [huv, ← div_eq_mul_inv]
    apply (eq_div_iff (mul_ne_zero hv0 (pow_ne_zero n hp0))).mpr
    rw [pow_sub₀ (algebraMap R E π) hp0 hmn]
    field_simp
  · rintro ⟨y, rfl⟩
    exact hR y
end DVRRange

section DyadicTower
variable {F E : Type*} [Field F] [Field E]
variable [Algebra ℚ_[2] F] [Algebra ℚ_[2] E] [Algebra F E] [IsScalarTower ℚ_[2] F E]
variable [FiniteDimensional ℚ_[2] F] [FiniteDimensional ℚ_[2] E]

/-- The two canonical spectral norms agree under the field inclusion. -/
theorem canonical_norm_algebraMap (x : F) :
    letI := FiniteExtension.normedFieldStructure F
    letI := FiniteExtension.normedFieldStructure E
    ‖algebraMap F E x‖ = ‖x‖ := by
  exact (spectralNorm.eq_of_tower (K := ℚ_[2]) (L := E) x).symm

variable [Algebra (FiniteExtension.Integers F) E]
local instance (priority := 2000) : SMul (FiniteExtension.Integers F) E :=
  Algebra.toSMul
variable [IsScalarTower (FiniteExtension.Integers F) F E]

/-- Integral base scalars lie in the target norm-integer ring. -/
def integerScalarAlgebra : Algebra (FiniteExtension.Integers F) (FiniteExtension.Integers E) :=
  ((algebraMap (FiniteExtension.Integers F) E).codRestrict (FiniteExtension.Integers E)
    (fun a => by
      apply (FiniteExtension.integer_mem_iff E _).mpr
      rw [IsScalarTower.algebraMap_apply (FiniteExtension.Integers F) F E,
        ← spectralNorm.eq_of_tower (K := ℚ_[2]) (L := E)]
      exact (FiniteExtension.integer_mem_iff F _).mp a.2)).toAlgebra

/-- The integer scalar map commutes with inclusion into the target field. -/
theorem integerScalarTower :
    letI := integerScalarAlgebra (F := F) (E := E)
    letI : SMul (FiniteExtension.Integers F) (FiniteExtension.Integers E) := Algebra.toSMul
    IsScalarTower (FiniteExtension.Integers F) (FiniteExtension.Integers E) E := by
  letI := integerScalarAlgebra (F := F) (E := E)
  letI : SMul (FiniteExtension.Integers F) (FiniteExtension.Integers E) := Algebra.toSMul
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Integrality over canonical base integers bounds the target spectral norm. -/
theorem norm_le_one_of_integral {x : E} (hx : IsIntegral (FiniteExtension.Integers F) x) :
    spectralNorm ℚ_[2] E x ≤ 1 := by
  letI := integerScalarAlgebra (F := F) (E := E)
  letI : SMul (FiniteExtension.Integers F) (FiniteExtension.Integers E) := Algebra.toSMul
  letI := integerScalarTower (F := F) (E := E)
  letI := FiniteExtension.normedFieldStructure E
  letI := FiniteExtension.ultrametric E
  exact (FiniteExtension.integer_mem_iff E x).mp
    ((Valuation.integer.integers (NormedField.valuation (K := E))).mem_of_integral
      (hx.tower_top (A := FiniteExtension.Integers E)))
end DyadicTower

section Source
universe u
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
variable {O : Type u} [CommRing O] [Algebra (FiniteExtension.Integers F) O]
variable [IsLocalRing O] [Module.Finite (FiniteExtension.Integers F) O]
variable [Algebra.Etale (FiniteExtension.Integers F) O]
local notation "A₀" => FiniteExtension.Integers F
local notation "E₀" => FractionRing O

/-- Every integral extension element has target spectral norm at most one. -/
theorem fraction_norm_le_one (x : O) :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  spectralNorm ℚ_[2] E₀ (algebraMap O E₀ x) ≤ 1 := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := FiniteExtension.normedFieldStructure E₀
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  exact norm_le_one_of_integral (F := F)
    ((Algebra.IsIntegral.isIntegral (R := A₀) x).map (IsScalarTower.toAlgHom A₀ O E₀))

/-- The mapped base uniformizer is contracting in the target spectral norm. -/
theorem fraction_uniformizer_norm_lt (π : A₀) (hπ : Irreducible π) :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  spectralNorm ℚ_[2] E₀ (algebraMap O E₀ (algebraMap A₀ O π)) < 1 := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := FiniteExtension.normedFieldStructure E₀
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  have hnorm :
      letI := FiniteExtension.normedFieldStructure F
      ‖(π : F)‖ < 1 := by
    letI := FiniteExtension.normedFieldStructure F
    letI := FiniteExtension.ultrametric F
    have h : (NormedField.valuation (K := F)) (π : F) < 1 :=
      Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hπ.not_isUnit
    exact_mod_cast h
  rw [← IsScalarTower.algebraMap_apply A₀ O E₀,
    ← LocalEtaleFraction.fraction_algebraMap (A := A₀) (O := O) F π]
  rw [← spectralNorm.eq_of_tower (K := ℚ_[2]) (L := E₀)]
  exact hnorm

/-- Target norm integers are exactly the image of the local algebra. -/
theorem fraction_norm_le_one_iff_range (x : E₀) :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  spectralNorm ℚ_[2] E₀ x ≤ 1 ↔ ∃ y : O, algebraMap O E₀ y = x := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := FiniteExtension.normedFieldStructure E₀
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A₀)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A₀
  have hp := LocalEtaleResidue.localUniformizer_irreducible (O := O)
    π hπ.ne_zero hπ.maximalIdeal_eq
  exact norm_le_one_iff_range (fraction_norm_le_one F) (algebraMap A₀ O π) hp
    (fraction_uniformizer_norm_lt F π hπ) x
/-- The integral inclusion lands in the target norm-integer ring. -/
def integerHom :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  O →ₐ[A₀] FiniteExtension.Integers E₀ := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  exact
    { toFun := fun x => ⟨algebraMap O E₀ x,
        (FiniteExtension.integer_mem_iff E₀ _).mpr (fraction_norm_le_one F x)⟩
      map_zero' := Subtype.ext (map_zero (algebraMap O E₀))
      map_one' := Subtype.ext (map_one (algebraMap O E₀))
      map_add' := fun x y => Subtype.ext (map_add (algebraMap O E₀) x y)
      map_mul' := fun x y => Subtype.ext (map_mul (algebraMap O E₀) x y)
      commutes' := fun a => Subtype.ext (IsScalarTower.algebraMap_apply A₀ O E₀ a).symm }

/-- The local finite étale algebra is the canonical norm-integer carrier. -/
def integerEquiv :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  O ≃ₐ[A₀] FiniteExtension.Integers E₀ := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  apply AlgEquiv.ofBijective (integerHom F)
  constructor
  · intro x y h
    exact (IsFractionRing.injective O E₀) (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := (fraction_norm_le_one_iff_range F (y : E₀)).mp
      ((FiniteExtension.integer_mem_iff E₀ _).mp y.2)
    exact ⟨x, Subtype.ext hx⟩

/-- The canonical integer-ring identification retains the literal field inclusion. -/
theorem integerEquiv_coe (x : O) :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  (integerEquiv F x : E₀) = algebraMap O E₀ x := by
  rfl

/-- The canonical residue fields agree under the integral-ring identification. -/
def residueEquiv :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  IsLocalRing.ResidueField O ≃+* FiniteExtension.Residue E₀ := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  letI : IsDiscreteValuationRing (FiniteExtension.Integers E₀) :=
    (FiniteExtension.integer_facts E₀).2.1
  exact IsLocalRing.ResidueField.mapEquiv (integerEquiv F).toRingEquiv

/-- The residue-field comparison is literally compatible with the two reductions. -/
theorem residueEquiv_reduction (x : O) :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  letI : IsDiscreteValuationRing (FiniteExtension.Integers E₀) :=
    (FiniteExtension.integer_facts E₀).2.1
  residueEquiv F (IsLocalRing.residue O x) =
    IsLocalRing.residue (FiniteExtension.Integers E₀) (integerEquiv F x) := by
  rfl

/-- The canonical target integer ring is a finite étale algebra over the base integers. -/
theorem integerFiniteEtale :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  Module.Finite A₀ (FiniteExtension.Integers E₀) ∧
    Algebra.Etale A₀ (FiniteExtension.Integers E₀) := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  exact ⟨Module.Finite.equiv (integerEquiv F).toLinearEquiv,
    Algebra.Etale.of_equiv (integerEquiv F)⟩

/-- The literal canonical integer-ring maximal ideals have relative ramification index one. -/
theorem integerRamificationIndex_one :
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  letI : IsDiscreteValuationRing (FiniteExtension.Integers E₀) :=
    (FiniteExtension.integer_facts E₀).2.1
  Ideal.ramificationIdx'
    (IsLocalRing.maximalIdeal A₀) (IsLocalRing.maximalIdeal (FiniteExtension.Integers E₀)) = 1 := by
  letI : IsDiscreteValuationRing A₀ := (FiniteExtension.integer_facts F).2.1
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A₀)
  letI : Algebra A₀ E₀ := inferInstance
  letI : SMul A₀ E₀ := Algebra.toSMul
  letI : IsScalarTower A₀ O E₀ := inferInstance
  letI := LocalEtaleFraction.fractionAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicAlgebra (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicFinite (A := A₀) (O := O) F
  letI := LocalEtaleFraction.fractionTower (A := A₀) (O := O) F
  letI := LocalEtaleFraction.dyadicTower (A := A₀) (O := O) F
  letI := integerScalarAlgebra (F := F) (E := E₀)
  letI : IsDiscreteValuationRing (FiniteExtension.Integers E₀) :=
    (FiniteExtension.integer_facts E₀).2.1
  letI := (integerFiniteEtale F (O := O)).1
  letI := (integerFiniteEtale F (O := O)).2
  exact LocalEtaleFraction.ramificationIndex_one

end Source

end LocalDensityMass.LocalEtaleNorm
