import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionParameterOwnPoint

/-! Name only the same own-point and sigma-image binding tail in abstract O.
The whole parameter equation and evaluation stay outside this tail.
No point or lift certificate is an input. These witnesses state no action. -/
noncomputable section
open IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
variable {O K : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O] [Field K] [Algebra κ K]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- The literal old binding tail, with the same internally formed whole points. -/
def reflectionOwnStageBindings (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) :=
        (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K) : Prop :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  ∀ (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m),
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    ∃ ownAt,
      ownAt = own ∧
      ∃ mappedAt,
        mappedAt = mapped

/-- Only the internally constructed points themselves witness the binding tail. -/
theorem reflectionOwnStageBindings_holds (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) :=
        (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K) :
    L.reflectionOwnStageBindings D i α σ := by
  dsimp only [reflectionOwnStageBindings]
  intro m hm
  exact ⟨_, rfl, _, rfl⟩

end LocalDensityMass.BasedLattice
