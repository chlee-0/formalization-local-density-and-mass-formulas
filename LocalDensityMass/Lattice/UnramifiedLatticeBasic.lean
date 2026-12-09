import LocalDensityMass.Lattice.UnramifiedNormLattice
import LocalDensityMass.Foundations.GroupSchemes.DyadicResidueIdentificationBasic
import LocalDensityMass.Foundations.LocalFields.LocalEtaleResidue

/-! Canonical lattice base change over the local finite étale integral
algebras. Domainhood, scalar injection, residue characteristic and finiteness
are derived. The source uniformizer and all Gram coefficients are retained. -/
noncomputable section
open Module IsLocalRing TensorProduct
universe u
namespace LocalDensityMass.LocalEtaleLattice
variable {A O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]

/-- Flatness derives the integral scalar injection. -/
theorem scalarInjective : Function.Injective (algebraMap A O) := by
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  exact FaithfulSMul.algebraMap_injective A O

/-- The receiving integral ring has characteristic zero from the same scalars. -/
theorem charZero [CharZero A] : CharZero O :=
  charZero_of_injective_algebraMap (scalarInjective (A := A) (O := O))
end LocalDensityMass.LocalEtaleLattice

namespace LocalDensityMass.DyadicBase
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
include D

/-- The reduction constructs finiteness of the canonical residue field. -/
theorem canonicalResidueFinite : Finite (ResidueField A) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Finite.of_injective D.residueFieldAlgEquiv D.residueFieldAlgEquiv.injective

/-- The reduction constructs characteristic two on the canonical residue field. -/
theorem canonicalResidueCharP : CharP (ResidueField A) 2 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact D.residueFieldAlgEquiv.toRingHom.charP D.residueFieldAlgEquiv.injective 2

variable (O : Type u) [CommRing O] [Algebra A O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]

/-- The receiving residue field is finite, without a finite-field input. -/
theorem localEtaleResidueFinite : Finite (ResidueField O) := by
  letI : IsLocalHom (algebraMap A O) := LocalEtaleResidue.scalarLocalHom
  letI : Finite (ResidueField A) := D.canonicalResidueFinite
  letI : Module.Finite (ResidueField A) (ResidueField O) := LocalEtaleResidue.residueFinite
  exact Module.finite_of_finite (ResidueField A)

/-- The local residue inclusion preserves characteristic two. -/
theorem localEtaleResidueCharP : CharP (ResidueField O) 2 := by
  letI : IsLocalHom (algebraMap A O) := LocalEtaleResidue.scalarLocalHom
  letI : CharP (ResidueField A) 2 := D.canonicalResidueCharP
  exact charP_of_injective_algebraMap (algebraMap (ResidueField A) (ResidueField O)).injective 2

/-- The same uniformizer, ramification exponent and unit produce the scalar
DyadicBase over the receiving residue field. -/
def localEtaleBase :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite (ResidueField O)
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    DyadicBase O (ResidueField O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite (ResidueField O)
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  refine ⟨algebraMap A O D.uniformizer,
    LocalEtaleResidue.localUniformizer_irreducible D.uniformizer
      D.uniformizer_irreducible.ne_zero D.uniformizer_irreducible.maximalIdeal_eq,
    residue O, Ideal.Quotient.mk_surjective, ?_, D.ramificationIndex,
    D.ramification_pos, Units.map (algebraMap A O) D.twoUnit, ?_⟩
  · rw [ker_residue]
    exact LocalEtaleResidue.maximalIdeal_eq D.uniformizer
      D.uniformizer_irreducible.maximalIdeal_eq
  · simpa [map_mul, map_pow, map_ofNat] using congrArg (algebraMap A O) D.two_eq
end LocalDensityMass.DyadicBase

namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    {n : ℕ} (L : BasedLattice A F n)

/-- The receiving lattice uses Frac O and the mapped Gram. -/
def localEtaleLattice :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    BasedLattice O (FractionRing O) n := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  exact L.receivingLattice (LocalEtaleLattice.scalarInjective (A := A) (O := O))

/-- Every Gram coefficient is the scalar image. -/
theorem localEtaleLattice_gram :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    (L.localEtaleLattice (O := O)).gram = L.gram.map (algebraMap A O) := rfl

/-- The full canonical pairing lattice commutes with unramified base change. -/
theorem localEtale_pairing_range (π : A) (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    LinearMap.range (L.scalarSubmoduleMap (O := O) (L.pairingLattice π i)) =
      (L.localEtaleLattice (O := O)).pairingLattice (algebraMap A O π) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI : Module.Free A O := inferInstance
  letI : Fintype (Module.Free.ChooseBasisIndex A O) := Fintype.ofFinite _
  exact L.receivingLattice_pairing_range (LocalEtaleLattice.scalarInjective (A := A))
    (Module.Free.chooseBasis A O) π i

/-- Every receiving test algebra has the same full matrix point group
under rebasing to the constructed integral lattice. -/
def localEtalePointEquiv {T : Type u} [CommRing T] [Algebra A T] [Algebra O T]
    [IsScalarTower A O T] :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    NaiveOrthogonal.Point L.gram T ≃* NaiveOrthogonal.Point (L.localEtaleLattice (O := O)).gram T := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  exact L.receivingPointEquiv (E := FractionRing O) (LocalEtaleLattice.scalarInjective (A := A))

theorem localEtalePointEquiv_coordinates {T : Type u} [CommRing T] [Algebra A T]
    [Algebra O T] [IsScalarTower A O T] (x : NaiveOrthogonal.Point L.gram T) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    (L.localEtalePointEquiv (O := O) x).matrix = x.matrix ∧
      (L.localEtalePointEquiv (O := O) x).inverse = x.inverse := ⟨rfl, rfl⟩

variable [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- Section 2 B_i′=B_i⊗A O: equality of the tensor image
and the receiving norm lattice, for every index. -/
theorem localEtale_norm_range (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    LinearMap.range (L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i)) =
      (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Finite (ResidueField A) := D.canonicalResidueFinite
  letI : CharP (ResidueField A) 2 := D.canonicalResidueCharP
  exact L.receivingLattice_norm_range (LocalEtaleLattice.scalarInjective (A := A))
    D.uniformizer D.uniformizer_irreducible.ne_zero i
/-- Exact scalar norm coordinates form a linear equivalence, keeping
all tensor vectors rather than merely membership of their images. -/
def localEtaleNormEquiv (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    O ⊗[A] L.normLattice D.uniformizer i ≃ₗ[O]
      (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  let f := (L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i)).codRestrict
    ((L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
    (fun w => by
      rw [← L.localEtale_norm_range D i]
      exact ⟨w, rfl⟩)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
      (congrArg Subtype.val h)
  · intro x
    have hx : x.val ∈ LinearMap.range (L.scalarSubmoduleMap (O := O)
        (L.normLattice D.uniformizer i)) := by
      simpa only [L.localEtale_norm_range D i] using x.property
    obtain ⟨w, hw⟩ := hx
    exact ⟨w, Subtype.ext hw⟩

/-- The norm equivalence is the same tensor coefficient inclusion. -/
theorem localEtaleNormEquiv_coordinates (i : ℕ) (w : O ⊗[A] L.normLattice D.uniformizer i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    (L.localEtaleNormEquiv D i w).val =
      L.scalarCoordinates (L.tensorNormInclusion D.uniformizer i w) := rfl

/-- The entire normalized quadratic polynomial agrees with the old tensor
extension, not only its diagonal or its residue values. -/
theorem localEtaleNormEquiv_normalized (i : ℕ) (w : O ⊗[A] L.normLattice D.uniformizer i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    (L.localEtaleLattice (O := O)).integralQValue (algebraMap A O D.uniformizer) i
      (L.localEtaleNormEquiv D i w) =
      L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  have hp : algebraMap A O D.uniformizer ≠ 0 := fun h =>
    D.uniformizer_irreducible.ne_zero
      (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : O) ≠ 0 from two_ne_zero) (pow_ne_zero i hp))
  rw [(L.localEtaleLattice (O := O)).integralQValue_spec]
  change (L.localEtaleLattice (O := O)).h (L.localEtaleNormEquiv D i w).val
    (L.localEtaleNormEquiv D i w).val = _
  rw [L.localEtaleNormEquiv_coordinates]
  change (L.receivingLattice (E := FractionRing O)
    (LocalEtaleLattice.scalarInjective (A := A) (O := O))).h _ _ = _
  rw [L.scalarCoordinates_pairing (LocalEtaleLattice.scalarInjective (A := A) (O := O)),
    L.tensorNormInclusion_self D.uniformizer i D.uniformizer_irreducible.ne_zero]
  simp only [map_pow]
end LocalDensityMass.BasedLattice
