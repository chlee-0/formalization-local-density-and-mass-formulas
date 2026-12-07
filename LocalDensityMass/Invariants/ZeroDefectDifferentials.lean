import LocalDensityMass.Invariants.DefectTermination

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass
universe u

/-- Zero torsion length is exactly torsion-freeness. No smoothness premise. -/
theorem torsion_length_zero_iff {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] :
    Module.length A (Submodule.torsion A M) = 0 ↔ Module.IsTorsionFree A M := by
  rw [Module.length_eq_zero_iff, Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact Submodule.subsingleton_iff_eq_bot

namespace AffineEtaleReduction.GroupAlgebra
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

/-- The finite natural defect of the group detects its identity-module torsion. -/
theorem identityDefect_zero_iff (G : GroupAlgebra A) (D : DyadicBase A κ) :
    G.identityDefect D = 0 ↔ Module.IsTorsionFree A (identityDifferential (A := A) G.carrier) := by
  rw [← torsion_length_zero_iff]
  have hc := G.identityDefect_coe D
  rw [← hc]
  constructor <;> intro h <;> exact_mod_cast h

/-- Finite generation over the DVR gives a free identity module. -/
theorem identity_free_of_defect_zero (G : GroupAlgebra A) (D : DyadicBase A κ)
    (h : G.identityDefect D = 0) : Module.Free A (identityDifferential (A := A) G.carrier) := by
  letI := (G.identityDefect_zero_iff D).mp h
  exact Module.free_of_finite_type_torsion_free'

/-- The invariant equivalence transports freeness to the whole group algebra. -/
theorem kaehler_free_of_defect_zero (G : GroupAlgebra A) (D : DyadicBase A κ)
    (h : G.identityDefect D = 0) : Module.Free G.carrier Ω[G.carrier⁄A] := by
  letI := G.identity_free_of_defect_zero D h
  exact Module.Free.of_equiv G.invariantDifferentialEquiv.symm

/-- With freeness derived, the remaining smoothness condition is exactly
vanishing of the group's base-A first cotangent homology. -/
theorem smooth_iff_h1_of_defect_zero (G : GroupAlgebra A) (D : DyadicBase A κ)
    (h : G.identityDefect D = 0) :
    Algebra.Smooth A G.carrier ↔ Subsingleton (Algebra.H1Cotangent A G.carrier) := by
  letI := G.kaehler_free_of_defect_zero D h
  letI : Algebra.FinitePresentation A G.carrier :=
    Algebra.FinitePresentation.of_finiteType (R := A) (A := G.carrier) |>.mp inferInstance
  constructor
  · intro hs
    letI := hs
    exact inferInstance
  · intro hh
    letI := hh
    letI : Algebra.FormallySmooth A G.carrier := ⟨inferInstance, inferInstance⟩
    exact ⟨inferInstance, inferInstance⟩

/-- Smoothness makes the counit pullback projective and hence torsion-free. -/
theorem defect_zero_of_smooth (G : GroupAlgebra A) (D : DyadicBase A κ)
    (hs : Algebra.Smooth A G.carrier) : G.identityDefect D = 0 := by
  letI := hs
  letI : Module.Projective A (identityDifferential (A := A) G.carrier) := by
    letI : Algebra G.carrier A := (counit (A := A) G.carrier).toAlgebra
    dsimp only [identityDifferential, IdentityDifferential.Module]
    exact Module.Projective.tensorProduct (R := A) (R₀ := G.carrier)
      (M := A) (N := Ω[G.carrier⁄A])
  apply (G.identityDefect_zero_iff D).mpr
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact Module.Flat.torsion_eq_bot

/-- Both necessary conditions concern the same group over its base. -/
theorem smooth_iff_defect_zero_and_h1 (G : GroupAlgebra A) (D : DyadicBase A κ) :
    Algebra.Smooth A G.carrier ↔ G.identityDefect D = 0 ∧
      Subsingleton (Algebra.H1Cotangent A G.carrier) := by
  constructor
  · intro hs
    letI := hs
    exact ⟨G.defect_zero_of_smooth D hs, inferInstance⟩
  · rintro ⟨hd, hh⟩
    exact (G.smooth_iff_h1_of_defect_zero D hd).mpr hh

/-- The criterion applies to the literal Over-Spec-A structure morphism. -/
theorem structure_smooth_iff_h1_of_defect_zero (G : GroupAlgebra A) (D : DyadicBase A κ)
    (h : G.identityDefect D = 0) :
    AlgebraicGeometry.Smooth (affine (A := A) G.carrier).hom ↔
      Subsingleton (Algebra.H1Cotangent A G.carrier) := by
  have he : AlgebraicGeometry.Smooth (affine (A := A) G.carrier).hom ↔
      Algebra.Smooth A G.carrier :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).trans
      RingHom.smooth_algebraMap
  exact he.trans (G.smooth_iff_h1_of_defect_zero D h)

end AffineEtaleReduction.GroupAlgebra
namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- The same source counit module is free at every zero-defect stage. -/
theorem geometricDilatationStage_identity_free_of_defect_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (h : L.geometricDilatationStage_identityDefect D m = 0) :
    Module.Free A (AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).identity_free_of_defect_zero D h

/-- Ambient group differentials, not a restriction to the contracted center. -/
theorem geometricDilatationStage_kaehler_free_of_defect_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (h : L.geometricDilatationStage_identityDefect D m = 0) :
    Module.Free (L.geometricDilatationStage D m).carrier
      Ω[(L.geometricDilatationStage D m).carrier⁄A] :=
  (L.geometricDilatationStage D m).kaehler_free_of_defect_zero D h

/-- This exact criterion retains the base-and algebra. -/
theorem geometricDilatationStage_smooth_iff_h1_of_defect_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (h : L.geometricDilatationStage_identityDefect D m = 0) :
    Algebra.Smooth A (L.geometricDilatationStage D m).carrier ↔
      Subsingleton (Algebra.H1Cotangent A (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).smooth_iff_h1_of_defect_zero D h

/-- The smoothness criterion includes its base-H¹ condition. -/
theorem geometricDilatationStage_smooth_iff_defect_zero_and_h1
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    Algebra.Smooth A (L.geometricDilatationStage D m).carrier ↔
      L.geometricDilatationStage_identityDefect D m = 0 ∧
      Subsingleton (Algebra.H1Cotangent A (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).smooth_iff_defect_zero_and_h1 D

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Numerical termination derives both free modules without any zero-defect certificate. -/
theorem geometricDilatationStage_free_differentials_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Module.Free A (AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier) ∧
    Module.Free (L.geometricDilatationStage D m).carrier
      Ω[(L.geometricDilatationStage D m).carrier⁄A] := by
  have h := L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm
  exact ⟨L.geometricDilatationStage_identity_free_of_defect_zero D m h,
    L.geometricDilatationStage_kaehler_free_of_defect_zero D m h⟩

/-- At each numerically terminal stage, smoothness is precisely its H¹=0. -/
theorem geometricDilatationStage_smooth_iff_h1_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth A (L.geometricDilatationStage D m).carrier ↔
      Subsingleton (Algebra.H1Cotangent A (L.geometricDilatationStage D m).carrier) :=
  L.geometricDilatationStage_smooth_iff_h1_of_defect_zero D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

/-- Numerical termination leaves exactly H¹ for the source structure morphism. -/
theorem geometricDilatationStage_structure_smooth_iff_h1_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    AlgebraicGeometry.Smooth (AffineEtaleReduction.affine (A := A)
      (L.geometricDilatationStage D m).carrier).hom ↔
      Subsingleton (Algebra.H1Cotangent A (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).structure_smooth_iff_h1_of_defect_zero D
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end BasedLattice
end LocalDensityMass
