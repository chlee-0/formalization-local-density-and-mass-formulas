import LocalDensityMass.Geometry.Components.ReflectionAndDickson.LinearAlgebraUnramifiedReflection

/-! Receiving reflections evaluated on the same old family and
supported canonical components. Source public proofs construct all receiving
domain/characteristic and norm-equivalence inputs. -/
noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

variable {O : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]

/-- The receiving integral reflection is the same old matrix
point. Domainhood and characteristic zero are constructed in the statement. -/
theorem localEtale_integralReflection (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    ∀ (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
      (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
        (algebraMap A O D.uniformizer) i v)),
      (L.localEtalePointEquiv (O := O)).symm
        ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint (algebraMap A O D.uniformizer) i
          (fun h => D.uniformizer_irreducible.ne_zero
            (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv) =
      L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v hv) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  exact L.localEtaleReflectionPoint_matrix D i

/-- All further receiving algebra maps preserve both matrices as the
same tensor reflection, including zero and nonflat targets. -/
theorem localEtale_integralReflection_scalar (i : ℕ) (T : Type u)
    [CommRing T] [Algebra A T] [Algebra O T] [IsScalarTower A O T] :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    ∀ (φ : O →ₐ[O] T)
      (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
      (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
        (algebraMap A O D.uniformizer) i v)),
      NaiveOrthogonal.Point.mapHom L.gram (φ.restrictScalars A)
        ((L.localEtalePointEquiv (O := O)).symm
          ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint (algebraMap A O D.uniformizer) i
            (fun h => D.uniformizer_irreducible.ne_zero
              (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv)) =
      L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        ((L.localEtaleReflectionPoint D i v hv).map (φ.restrictScalars A)) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  intro φ v hv
  rw [L.localEtale_integralReflection D i v hv]
  exact (L.reflectionMatrixPoint_natural D.uniformizer i D.uniformizer_irreducible.ne_zero
    (φ.restrictScalars A) (L.localEtaleReflectionPoint D i v hv)).symm

end LocalDensityMass.BasedLattice
