import LocalDensityMass.LocalDensity.Dyadic.PhysicalLieFromCotangent
import LocalDensityMass.Geometry.Smoothening.IntegralLieCurveTangent

/-! Physical Lie-lattice equality.
This uses the same differential and the whole J_L. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- The source cotangent-dual comparison followed by A->F. -/
def identityDualFieldMatrix :
    (AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) →ₗ[A]
        Matrix (Fin n) (Fin n) F :=
  ((Algebra.ofId A F).mapMatrix.toLinearMap).comp (L.identityDualMatrix D m)

/-- The same source dual comparison remains injective over F. -/
theorem identityDualFieldMatrix_injective :
    Function.Injective (L.identityDualFieldMatrix D m) := by
  intro ell eta h
  apply L.identityDualMatrix_injective D m
  ext a b
  apply IsFractionRing.injective A F
  exact congrArg (fun X : Matrix (Fin n) (Fin n) F => X a b) h

/-- Lie(G)_A inside the End_F(V),as the image of its differential. -/
def physicalLieImage : Submodule A (Matrix (Fin n) (Fin n) F) :=
  LinearMap.range (L.identityDualFieldMatrix D m)

/-- The exact curve supplies every generator. The whole A-span/supremum follows. -/
theorem integralExteriorLieImage_le_sourcePhysicalLieImage :
    L.integralExteriorLieImage D ≤ L.physicalLieImage D m := by
  let I := L.physicalLieImage D m
  have hj : L.integralExteriorLattice D ≤
      I.comap (L.exteriorLieMap.restrictScalars A) := by
    change (⨆ i, L.latticeWedge D i) ≤ _
    refine iSup_le fun i => ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    change L.exteriorLieMap
      (((algebraMap A F D.uniformizer)⁻¹^i) •
        exteriorPower.ιMulti F 2 ![fun j => algebraMap A F (v.val j),
          fun j => algebraMap A F (w.val j)]) ∈ I
    refine ⟨L.lieCurveCotangentDual D i v w m,?_⟩
    change (L.identityDualMatrix D m (L.lieCurveCotangentDual D i v w m)).map
      (algebraMap A F) = _
    rw [L.lieCurveCotangentDual_matrix]
    exact L.lieCurveTangentMatrix_eq_rho D i v w
  intro X hX
  obtain ⟨e,he,heq⟩ := Submodule.mem_map.mp hX
  have h := hj he
  change L.exteriorLieMap e ∈ I at h
  simpa only [show L.exteriorLieMap e = X from heq] using h

/-- Independently source-cotangent inclusion, with hm EXPLICIT. -/
theorem physicalLieImage_le_integralExteriorLieImage
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.physicalLieImage D m ≤ L.integralExteriorLieImage D := by
  rintro X ⟨ell,rfl⟩
  exact L.identityDualMatrix_mem_integralExteriorLieImage D m hm ell

/-- The integral Lie lattice is the image ρ(J_L) of the entire exterior lattice. -/
theorem physicalLieImage_eq_integralExteriorLieImage
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.physicalLieImage D m = L.integralExteriorLieImage D :=
  le_antisymm (L.physicalLieImage_le_integralExteriorLieImage D m hm)
    (L.integralExteriorLieImage_le_sourcePhysicalLieImage D m)

end LocalDensityMass.BasedLattice
