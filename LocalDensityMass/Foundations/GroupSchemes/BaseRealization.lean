module

public import LocalDensityMass.Lattice.LocalLattice
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

/-! Algebraic realization of the dyadic base from a DVR and finite residue
field of characteristic two. Completeness and finite extensions of Q₂ are
separate local-field obligations, not consequences asserted here. -/

noncomputable section
namespace LocalDensityMass.DyadicBase

variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

omit [Fintype κ] in
/-- The dyadic ramification equation follows from DVR factorization; residue
characteristic two rules out exponent zero without an unramified restriction. -/
theorem two_factorization (π : A) (hπ : Irreducible π) (ρ : A →+* κ) :
    ∃ (e : ℕ) (u : Aˣ), 0 < e ∧ (2 : A) = (u : A) * π ^ e := by
  have htwo : (2 : A) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨e, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible htwo hπ
  refine ⟨e, u, ?_, he⟩
  by_contra hn
  have he0 : e = 0 := Nat.eq_zero_of_not_pos hn
  have hunit : (2 : A) = (u : A) := by simpa [he0] using he
  have hz : ρ (u : A) = 0 := by
    rw [← hunit, map_ofNat]
    exact CharP.cast_eq_zero κ 2
  exact (u.isUnit.map ρ).ne_zero hz

/-- Keep the supplied uniformizer and reduction, deriving the positive
ramification exponent and unit rather than accepting factorization inputs. -/
def ofReduction (π : A) (hπ : Irreducible π) (ρ : A →+* κ)
    (hρ : Function.Surjective ρ) (hker : RingHom.ker ρ = Ideal.span {π}) :
    LocalDensityMass.DyadicBase A κ := by
  let h := two_factorization π hπ ρ
  let e := h.choose
  let u := h.choose_spec.choose
  exact {
    uniformizer := π
    uniformizer_irreducible := hπ
    reduction := ρ
    reduction_surjective := hρ
    reduction_kernel := hker
    ramificationIndex := e
    ramification_pos := h.choose_spec.choose_spec.1
    twoUnit := u
    two_eq := h.choose_spec.choose_spec.2 }

@[simp] theorem ofReduction_uniformizer (π : A) (hπ : Irreducible π) (ρ : A →+* κ)
    (hρ : Function.Surjective ρ) (hker : RingHom.ker ρ = Ideal.span {π}) :
    (ofReduction π hπ ρ hρ hker).uniformizer = π := rfl

@[simp] theorem ofReduction_reduction (π : A) (hπ : Irreducible π) (ρ : A →+* κ)
    (hρ : Function.Surjective ρ) (hker : RingHom.ker ρ = Ideal.span {π}) :
    (ofReduction π hπ ρ hρ hker).reduction = ρ := rfl

variable (A) [Fintype (IsLocalRing.ResidueField A)] [CharP (IsLocalRing.ResidueField A) 2]

/-- The canonical residue field of a DVR supplies the reduction and
kernel. Uniformizer existence is Mathlib's DVR theorem, not a new assumption. -/
def ofDVR : LocalDensityMass.DyadicBase A (IsLocalRing.ResidueField A) := by
  let π := (IsDiscreteValuationRing.exists_irreducible A).choose
  have hπ : Irreducible π := (IsDiscreteValuationRing.exists_irreducible A).choose_spec
  exact ofReduction π hπ (IsLocalRing.residue A) IsLocalRing.residue_surjective
    (IsLocalRing.ker_residue.trans hπ.maximalIdeal_eq)

@[simp] theorem ofDVR_reduction :
    (ofDVR A).reduction = IsLocalRing.residue A := rfl

variable {A}

omit [Fintype (IsLocalRing.ResidueField A)] [CharP (IsLocalRing.ResidueField A) 2] in
/-- The recorded exponent is precisely the normalized DVR valuation of two,
independently of the chosen uniformizer and factorization witnesses. -/
theorem ramification_eq_valuation (D : LocalDensityMass.DyadicBase A κ) :
    IsDiscreteValuationRing.addVal A (2 : A) = (D.ramificationIndex : ℕ∞) :=
  IsDiscreteValuationRing.addVal_def _ D.twoUnit D.uniformizer_irreducible
    D.ramificationIndex D.two_eq

end LocalDensityMass.DyadicBase
