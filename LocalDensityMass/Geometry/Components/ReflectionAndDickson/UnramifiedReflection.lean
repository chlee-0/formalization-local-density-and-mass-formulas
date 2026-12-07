import LocalDensityMass.Geometry.Components.ReflectionAndDickson.LinearAlgebraUnramifiedReflection
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.UnramifiedReflectionBasic
import LocalDensityMass.Foundations.LatticeTheory.GeometricIntegralLifts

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

/-- Any old unit-norm reflection with a geometric reduction has an
supported index. Residue ranks and point-density assumptions are absent. -/
theorem tensorReflectionPoint_mem_residualIndices (i : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (_ρ : S →ₐ[A] AlgebraicClosure κ)
      (_p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero S),
      i ∈ L.residualIndices D := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p
  rw [L.mem_residualIndices]
  intro hs
  letI := hs
  have hz (v : L.normLattice D.uniformizer i) :
      algebraMap A (AlgebraicClosure κ) (L.integralQValue D.uniformizer i v) = 0 := by
    have he : (L.quadraticKernel D i).mkQ v = 0 := Subsingleton.elim _ _
    have hk : v ∈ L.quadraticKernel D i := by
      rw [← Submodule.ker_mkQ (L.quadraticKernel D i)]
      exact he
    change algebraMap κ (AlgebraicClosure κ) (D.reduction (L.integralQValue D.uniformizer i v)) = 0
    have hr : D.reduction (L.integralQValue D.uniformizer i v) = 0 := hk.1
    rw [hr, map_zero]
  have hq : L.tensorNormalizedQuadratic (T := AlgebraicClosure κ)
      D.uniformizer i D.uniformizer_irreducible.ne_zero = 0 := by
    apply baseChange_ext
    intro v
    simp only [tensorNormalizedQuadratic_tmul, hz, zero_mul, QuadraticMap.zero_apply]
  have hp := (p.map ρ).norm_eq
  rw [hq, QuadraticMap.zero_apply] at hp
  exact (p.map ρ).normUnit.ne_zero hp

variable {O : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]

variable [IsAdicComplete (maximalIdeal A) A]

/-- The entire receiving unary lift is evaluation of the same
reflection family, without a new scalar-model identification. -/
theorem localEtale_integralReflection_source (m i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    ∀ (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
      (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
        (algebraMap A O D.uniformizer) i v)),
      L.isometryAlgebraMap D m O
        ((L.localEtalePointEquiv (O := O)).symm
          ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
            (algebraMap A O D.uniformizer) i
            (fun h => D.uniformizer_irreducible.ne_zero
              (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv)) =
      ((L.reflectionOpenRepresented D.uniformizer i D.uniformizer_irreducible.ne_zero O).symm
        (L.localEtaleReflectionPoint D i v hv)).comp (L.reflectionFamilyAlgebraMap D m i) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  intro v hv
  rw [L.localEtale_integralReflection D i v hv]
  exact (L.reflectionFamilyAlgebraMap_evaluation D m i O _).symm

/-- Every receiving unary reduction gives the same old supported canonical
component element. Both full point projections and the chosen O→closure map remain. -/
theorem localEtale_integralReflection_component (m i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ)
      (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
      (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
        (algebraMap A O D.uniformizer) i v)),
      ∃ hi : i ∈ L.residualIndices D,
      L.componentProjection D m
        (L.integralLiftGeometricPoint D m O ρ
          (L.isometryAlgebraMap D m O
            ((L.localEtalePointEquiv (O := O)).symm
              ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
                (algebraMap A O D.uniformizer) i
                (fun h => D.uniformizer_irreducible.ne_zero
                  (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv)))) =
      L.reflectionComponentElement D m i hi := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ v hv
  let p := L.localEtaleReflectionPoint D i v hv
  have hi := L.tensorReflectionPoint_mem_residualIndices D i O ρ p
  refine ⟨hi, ?_⟩
  rw [L.localEtale_integralReflection D i v hv]
  exact L.reflectionComponentElement_value D m i hi O ρ p
end LocalDensityMass.BasedLattice
