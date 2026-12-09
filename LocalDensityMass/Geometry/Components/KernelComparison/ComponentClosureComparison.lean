import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClosureScalarBridge
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldBaseChange
import LocalDensityMass.Geometry.Components.RationalDescent.SplitComponentFieldCoordinates

/-! Common closure of every field K/kappa. Same old closure embedding,
full tensor equivalences and entire comparison square are constructed
internally. General field factor descent/group quotient formation remain separate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
variable (K : Type u) [Field K] [Algebra κ K]

/-- Entire base-field target tensor is recovered in the further old closure. -/
def fieldClosureComponentEquiv :
    letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
    letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
    letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    letI : Module K (AlgebraicClosure K) := Algebra.toModule
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure K) := Algebra.toModule
    letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
    letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
    letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
    letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
    letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
    letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
    letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
    letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
    AlgebraicClosure K ⊗[K] L.componentFieldAlgebra D m K ≃ₐ[AlgebraicClosure K]
      AlgebraicClosure K ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m := by
  letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
  letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
  letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure K) := Algebra.toModule
  letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
  letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
  letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
  letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.componentFieldAlgebraAlgebra D m K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  exact (ComponentClosureScalar.rightCancel (k := κ) (K := K)).trans
    (ComponentClosureScalar.extend (L.invariantScalarExtensionEquiv D m))

/-- Entire base-field tensor is recovered in the same retained geometric ring. -/
def fieldClosureResidueEquiv :
    letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
    letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
    letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    letI : Module K (AlgebraicClosure K) := Algebra.toModule
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure K) := Algebra.toModule
    letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
    letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
    letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
    letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
    letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
    letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
    letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
    letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
    AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K ≃ₐ[AlgebraicClosure K]
      L.extendedGeometricComponentRing D m (AlgebraicClosure K) := by
  letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
  letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
  letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure K) := Algebra.toModule
  letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
  letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
  letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
  letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.componentFieldAlgebraAlgebra D m K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  exact (ComponentClosureScalar.rightCancel (k := κ) (K := K)).trans
    (ComponentClosureScalar.extend (L.residueTensorEquiv D m))

/-- Every target/base/field coefficient is retained in the true common-closure equivalence. -/
theorem fieldClosureComponentEquiv_tmul
    (a : AlgebraicClosure K) (b : L.invariantComponentAlgebra D m) (x : K) :
    letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
    letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
    letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    letI : Module K (AlgebraicClosure K) := Algebra.toModule
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure K) := Algebra.toModule
    letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
    letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
    letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
    letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
    letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
    letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
    letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
    letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
    L.fieldClosureComponentEquiv D m K (a ⊗ₜ[K] (b ⊗ₜ[κ] x)) =
      (algebraMap K (AlgebraicClosure K) x * a) ⊗ₜ[AlgebraicClosure κ]
        (L.invariantScalarExtensionEquiv D m (1 ⊗ₜ[κ] b)) := by
  letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
  letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
  letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure K) := Algebra.toModule
  letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
  letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
  letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
  letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.componentFieldAlgebraAlgebra D m K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  change ComponentClosureScalar.extend (E := AlgebraicClosure K)
    (L.invariantScalarExtensionEquiv D m)
    (ComponentClosureScalar.rightCancel (k := κ) (K := K) (a ⊗ₜ[K] (b ⊗ₜ[κ] x))) = _
  rw [ComponentClosureScalar.rightCancel_tmul, ComponentClosureScalar.extend_tmul]

/-- All source and scalar coefficients retain the geometric scalar map. -/
theorem fieldClosureResidueEquiv_tmul
    (a : AlgebraicClosure K) (s : L.componentResidueRing D m) (x : K) :
    letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
    letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
    letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    letI : Module K (AlgebraicClosure K) := Algebra.toModule
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure K) := Algebra.toModule
    letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
    letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
    letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
    letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
    letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
    letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
    letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
    letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
    L.fieldClosureResidueEquiv D m K (a ⊗ₜ[K] (s ⊗ₜ[κ] x)) =
      (algebraMap K (AlgebraicClosure K) x * a) ⊗ₜ[AlgebraicClosure κ]
        (L.residueTensorEquiv D m (1 ⊗ₜ[κ] s)) := by
  letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
  letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
  letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure K) := Algebra.toModule
  letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
  letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
  letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
  letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.componentFieldAlgebraAlgebra D m K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  change ComponentClosureScalar.extend (E := AlgebraicClosure K)
    (L.residueTensorEquiv D m)
    (ComponentClosureScalar.rightCancel (k := κ) (K := K) (a ⊗ₜ[K] (s ⊗ₜ[κ] x))) = _
  rw [ComponentClosureScalar.rightCancel_tmul, ComponentClosureScalar.extend_tmul]

/-- Scalar extension of the same K comparison, on the entire field source. -/
def fieldClosureCoordinateMap :
    letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
    letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
    letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    letI : Module K (AlgebraicClosure K) := Algebra.toModule
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure K) := Algebra.toModule
    letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
    letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
    letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
    letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
    letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
    letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
    letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
    letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
    AlgebraicClosure K ⊗[K] L.componentFieldAlgebra D m K →ₐ[AlgebraicClosure K]
      AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K := by
  letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
  letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
  letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure K) := Algebra.toModule
  letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
  letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
  letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
  letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.componentFieldAlgebraAlgebra D m K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  exact ComponentSplitField.scalarMap (k := K) (K := AlgebraicClosure K)
    (B := L.componentFieldAlgebra D m K) (R := L.residueFieldAlgebra D m K)
    (L.fieldComponentCoordinateMap D m K)

/-- Entire common-closure square agrees with same split comparison;
all towers/equivalences/maps are constructed, not supplied as certificates. -/
theorem fieldClosureCoordinateMap_square
    (z : letI := L.componentFieldAlgebraAlgebra D m K
      AlgebraicClosure K ⊗[K] L.componentFieldAlgebra D m K) :
    letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
    letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
    letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    letI : Module K (AlgebraicClosure K) := Algebra.toModule
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure K) := Algebra.toModule
    letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
    letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
    letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
    letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
    letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
    letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
    letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
    letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
    L.fieldClosureResidueEquiv D m K (L.fieldClosureCoordinateMap D m K z) =
      L.splitComponentFieldCoordinateMap D m (AlgebraicClosure K)
        (L.fieldClosureComponentEquiv D m K z) := by
  letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
  letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
  letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure K) := Algebra.toModule
  letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
  letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
  letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
  letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.componentFieldAlgebraAlgebra D m K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  have h : (L.residueTensorEquiv D m).toAlgHom.comp
      (ComponentSplitField.scalarMap (K := AlgebraicClosure κ) (L.residueComponentCoordinateMap D m)) =
      (L.splitComponentCoordinateMap D m).comp (L.invariantScalarExtensionEquiv D m).toAlgHom :=
    L.residueComponentBaseChangeMap_square D m
  change ComponentClosureScalar.extend (E := AlgebraicClosure K) (L.residueTensorEquiv D m)
    (ComponentClosureScalar.rightCancel (k := κ) (K := K)
      (ComponentSplitField.scalarMap (k := K) (K := AlgebraicClosure K)
    (B := L.componentFieldAlgebra D m K) (R := L.residueFieldAlgebra D m K)
    (L.fieldComponentCoordinateMap D m K) z)) = _
  have hn := ComponentClosureScalar.rightCancel_natural (k := κ) (K := K)
    (E := AlgebraicClosure K) (L.residueComponentCoordinateMap D m) z
  change ComponentClosureScalar.extend (E := AlgebraicClosure K) (L.residueTensorEquiv D m)
    (ComponentClosureScalar.rightCancel (k := κ) (K := K)
      (ComponentSplitField.scalarMap (K := AlgebraicClosure K)
        (ComponentAffineField.coordinateMap K (L.residueComponentCoordinateMap D m)) z)) = _
  rw [hn]
  exact ComponentClosureScalar.extend_square (L.invariantScalarExtensionEquiv D m)
    (L.residueTensorEquiv D m) (L.residueComponentCoordinateMap D m)
    (L.splitComponentCoordinateMap D m) h _

/-- Every finite-etale target over the NEW closure factors uniquely
through the same K comparison extended to that closure. -/
theorem fieldClosureFiniteEtale_existsUnique
    (T : Type u) [CommRing T] [Algebra (AlgebraicClosure K) T]
    [Module.Finite (AlgebraicClosure K) T] [Algebra.Etale (AlgebraicClosure K) T]
    (φ : letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
      letI : Module K (AlgebraicClosure K) := Algebra.toModule
      letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
      letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
      letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
      letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
      letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
      letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
      T →ₐ[AlgebraicClosure K] AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) :
    letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
    letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
    letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    letI : Module K (AlgebraicClosure K) := Algebra.toModule
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure K) := Algebra.toModule
    letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
    letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
    letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
    letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
    letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
    letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
    letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
    letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
    ∃! χ : T →ₐ[AlgebraicClosure K] AlgebraicClosure K ⊗[K] L.componentFieldAlgebra D m K,
      (L.fieldClosureCoordinateMap D m K).comp χ = φ := by
  letI : Algebra κ (AlgebraicClosure K) := ComponentClosureScalar.baseAlgebra (k := κ) (K := K)
  letI : Algebra (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureAlgebra (k := κ) (K := K)
  letI : SMul κ (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure K) := Algebra.toModule
  letI : Module (AlgebraicClosure κ) (AlgebraicClosure K) := Algebra.toModule
  letI : IsScalarTower κ K (AlgebraicClosure K) := ComponentClosureScalar.baseTower (k := κ) (K := K)
  letI : IsScalarTower κ (AlgebraicClosure κ) (AlgebraicClosure K) := ComponentClosureScalar.oldClosureTower (k := κ) (K := K)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : CommRing (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : SMul K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
  letI : Module K (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.componentFieldAlgebraAlgebra D m K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  let eB := L.fieldClosureComponentEquiv D m K
  let eS := L.fieldClosureResidueEquiv D m K
  obtain ⟨ψ, hψ, huniq⟩ := L.splitComponentFieldFiniteEtale_existsUnique D m
    (AlgebraicClosure K) T (eS.toAlgHom.comp φ)
  let χ := eB.symm.toAlgHom.comp ψ
  have hχ : (L.fieldClosureCoordinateMap D m K).comp χ = φ := by
    apply AlgHom.ext
    intro t
    apply eS.injective
    change eS (L.fieldClosureCoordinateMap D m K (eB.symm (ψ t))) = eS (φ t)
    rw [L.fieldClosureCoordinateMap_square]
    change L.splitComponentFieldCoordinateMap D m (AlgebraicClosure K)
      (eB (eB.symm (ψ t))) = eS (φ t)
    rw [eB.apply_symm_apply]
    exact AlgHom.congr_fun hψ t
  refine ⟨χ, hχ, ?_⟩
  intro χ' hχ'
  have hh : (L.splitComponentFieldCoordinateMap D m (AlgebraicClosure K)).comp
      (eB.toAlgHom.comp χ') = eS.toAlgHom.comp φ := by
    apply AlgHom.ext
    intro t
    change L.splitComponentFieldCoordinateMap D m (AlgebraicClosure K) (eB (χ' t)) = eS (φ t)
    rw [← L.fieldClosureCoordinateMap_square]
    exact congrArg eS (AlgHom.congr_fun hχ' t)
  have he := huniq (eB.toAlgHom.comp χ') hh
  apply AlgHom.ext
  intro t
  apply eB.injective
  change eB (χ' t) = eB (eB.symm (ψ t))
  rw [eB.apply_symm_apply]
  exact AlgHom.congr_fun he t

end LocalDensityMass.BasedLattice
