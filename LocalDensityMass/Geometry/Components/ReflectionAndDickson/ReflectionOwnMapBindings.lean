import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionParameterOwnPoint

/-! Consume the complete alpha-own/identity and transport it through the
same sigma map. The norm vector, norm unit and both arrays remain.
No source-family action or independent symmetry formula is asserted. -/
noncomputable section
open IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
variable {O K : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O] [Field K] [Algebra κ K]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Equality of the entire points before and after the same sigma. -/
def reflectionOwnMapBindings (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) :=
        (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K) : Prop :=
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  let own := L.reflectionParameterOwnPoint (O := O) D i α
  let mapped := QuadraticOrthogonal.pointMap
    (A := κ) (M := L.Residual D i) (T := ResidueField O) (U := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ own
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  let p := (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero).map α
  let v := L.localEtaleNormEquiv D i p.vector
  let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
    rw [L.localEtaleNormEquiv_normalized]
    exact p.norm_eq ▸ p.normUnit.isUnit
  let native := L.schemeResidualSymmetryPoint (O := O) D i v hv
  own = native ∧
    mapped = QuadraticOrthogonal.pointMap
      (A := κ) (M := L.Residual D i) (T := ResidueField O) (U := K)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ native

/-- Use the whole identity, then its congrArg under the map. -/
theorem reflectionOwnMapBindings_holds (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) :=
        (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K) :
    L.reflectionOwnMapBindings D i α σ := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  dsimp only [reflectionOwnMapBindings]
  have h := L.reflectionParameterOwnPoint_eq (O := O) D i α
  exact ⟨h, congrArg (QuadraticOrthogonal.pointMap
    (A := κ) (M := L.Residual D i) (T := ResidueField O) (U := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ) h⟩

end LocalDensityMass.BasedLattice
