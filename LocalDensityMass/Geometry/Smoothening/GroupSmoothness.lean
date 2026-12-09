import LocalDensityMass.Geometry.Smoothening.GroupSmoothDescent
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IdentityNeighborhood
import LocalDensityMass.Invariants.ZeroDefectDifferentials

/-! Whole source-group smoothness over A at zero identity defect.
Every complete-DVR source constructs the neighborhood and all flat/fibre/
finite-presentation hypotheses. Same eq2a/smoothening remains a separate task. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A] [Algebra.FinitePresentation A B] [Module.Flat A B]
  [GrpObj (affine (A := A) B)]
attribute [local instance] Over.cartesianMonoidalCategory
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))
variable (hN : IdentityNeighborhoodConclusion G a c ε hε)
include hN

/-- The proved same identity open gives whole-source Smooth over A. -/
theorem group_smooth_of_identityChart : Algebra.Smooth A B := by
  obtain ⟨hlocal, hlocalH1, t, ht, htAmbient, hker, hbij, hs, hfp, hOpen, hprojection, hpoint⟩ := hN
  let V := IdentityOpen G a c t
  let ψ : B →ₐ[A] V := IsScalarTower.toAlgHom A B V
  let η : V →ₐ[A] A := identityOpenCounit G a c ε hε t ht
  letI : Algebra.Smooth A V := hs
  letI : IsOpenImmersion (affineMap ψ).left := hOpen
  exact GroupSmoothDescent.group_smooth (A := A) B V ψ η

/-- The global stage algebra's base-H1 now vanishes by Smooth. -/
theorem group_h1 : Subsingleton (Algebra.H1Cotangent A B) := by
  letI := group_smooth_of_identityChart G a c ε hε hN
  infer_instance

/-- The same global Over-Spec-A structure morphism is Smooth. -/
theorem group_projection_smooth : Smooth (affine (A := A) B).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (group_smooth_of_identityChart G a c ε hε hN)

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- Scheme flatness reflects to the coordinate module. -/
theorem geometricDilatationStage_moduleFlat (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    Module.Flat A (L.geometricDilatationStage D m).carrier := by
  have h := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mp
    (L.geometricDilatationStage_flat D m)
  exact RingHom.flat_algebraMap_iff.mp h

/-- Zero defect gives Smooth of the entire stage group algebra over A. -/
theorem geometricDilatationStage_smooth_of_defect_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hz : L.geometricDilatationStage_identityDefect D m = 0) :
    Algebra.Smooth A (L.geometricDilatationStage D m).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  letI : Module.Flat A B.carrier := L.geometricDilatationStage_moduleFlat D m
  letI : Algebra.FinitePresentation A B.carrier :=
    Algebra.FinitePresentation.of_finiteType (R := A) (A := B.carrier) |>.mp inferInstance
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hgeneric, hkernel, hspecial, hcompletion,
      hcoordinates, hparameters, hsecond, hlifted, hcompleted, hlocal, hN⟩ :=
    L.geometricDilatationStage_smoothIdentityNeighborhood D m hz
  exact group_smooth_of_identityChart _ _ _ _ hε hN

/-- The global group is Smooth exactly at zero identity defect. -/
theorem geometricDilatationStage_smooth_iff_defect_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    Algebra.Smooth A (L.geometricDilatationStage D m).carrier ↔
      L.geometricDilatationStage_identityDefect D m = 0 :=
  ⟨fun hs => (L.geometricDilatationStage D m).defect_zero_of_smooth D hs,
    L.geometricDilatationStage_smooth_of_defect_zero D m⟩

/-- Base-H1 of the entire stage algebra at zero defect. -/
theorem geometricDilatationStage_h1_of_defect_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hz : L.geometricDilatationStage_identityDefect D m = 0) :
    Subsingleton (Algebra.H1Cotangent A (L.geometricDilatationStage D m).carrier) := by
  letI := L.geometricDilatationStage_smooth_of_defect_zero D m hz
  infer_instance

/-- The global source structure morphism at zero defect is Smooth. -/
theorem geometricDilatationStage_projection_smooth_of_defect_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hz : L.geometricDilatationStage_identityDefect D m = 0) :
    Smooth (affine (A := A) (L.geometricDilatationStage D m).carrier).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (L.geometricDilatationStage_smooth_of_defect_zero D m hz)

/-- The numerically terminal source is genuinely Smooth, not merely defect zero. -/
theorem geometricDilatationStage_smooth_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth A (L.geometricDilatationStage D m).carrier :=
  L.geometricDilatationStage_smooth_of_defect_zero D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

/-- Entire terminal H1 and structure-map smoothness retain the same stage. -/
theorem geometricDilatationStage_terminalSmooth
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth A (L.geometricDilatationStage D m).carrier ∧
    Subsingleton (Algebra.H1Cotangent A (L.geometricDilatationStage D m).carrier) ∧
    Smooth (affine (A := A) (L.geometricDilatationStage D m).carrier).hom := by
  have hz := L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm
  exact ⟨L.geometricDilatationStage_smooth_of_defect_zero D m hz,
    L.geometricDilatationStage_h1_of_defect_zero D m hz,
    L.geometricDilatationStage_projection_smooth_of_defect_zero D m hz⟩

end LocalDensityMass.BasedLattice
