import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusDescent
import LocalDensityMass.Foundations.GroupCentres.EtaleCenterDescent

/-! Effective descent of the same geometric full-family ideal to its contraction
in the residue fiber. No comparison with the residue-valued evaluation
ideal, arbitrary-extension formation, or smoothening is asserted. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A : Type u} [CommRing A] {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K]
local instance effectiveBaseCommRing : CommRing (FiberRing H F k) :=
  Algebra.TensorProduct.instCommRing
local instance effectiveExtensionCommRing : CommRing (FiberRing H F K) :=
  Algebra.TensorProduct.instCommRing
local instance effectiveIteratedCommRing : CommRing (K ⊗[k] FiberRing H F k) :=
  Algebra.TensorProduct.instCommRing

/-- Literal coefficient inclusion from the residue fiber into its extension. -/
def residueFiberMap : FiberRing H F k →ₐ[A] FiberRing H F K :=
  fiberMap H F (IsScalarTower.toAlgHom A k K)

/-- The tensor-associativity/base-change comparison, as a K-algebra map. -/
def iteratedFiberEquiv : K ⊗[k] FiberRing H F k ≃ₐ[K] FiberRing H F K :=
  Algebra.TensorProduct.cancelBaseChange A k K K (CoordinateRing H F)

@[simp] theorem iteratedFiberEquiv_tmul (a : K) (b : k) (r : CoordinateRing H F) :
    iteratedFiberEquiv H F k K (a ⊗ₜ[k] (b ⊗ₜ[A] r)) = (b • a) ⊗ₜ[A] r := rfl

/-- Base coefficients are included by the literal residue scalar map. -/
theorem iteratedFiberEquiv_includeRight :
    (iteratedFiberEquiv H F k K).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight : FiberRing H F k →ₐ[k]
        K ⊗[k] FiberRing H F k).toRingHom = (residueFiberMap H F k K).toRingHom :=
  FrobeniusDescent.cancelBaseChange_includeRight (CoordinateRing H F)

/-- Coefficient twisting commutes with the literal iterated tensor comparison. -/
theorem iteratedFiberEquiv_twist (σ : K ≃ₐ[k] K) (z : K ⊗[k] FiberRing H F k) :
    iteratedFiberEquiv H F k K (FrobeniusDescent.tensorCoefficients σ z) =
      fiberEquiv H F (σ.restrictScalars A) (iteratedFiberEquiv H F k K z) :=
  FrobeniusDescent.cancelBaseChange_twist (CoordinateRing H F) σ z

/-- The descended ideal is the geometric ideal's contraction. It is not
being defined as the ideal tested only on residue-field-valued points. -/
def descendedIdeal : Ideal (FiberRing H F k) :=
  (ideal H F K).comap (residueFiberMap H F k K).toRingHom

/-- The literal iterated ideal inherits stability from the full-family ideal. -/
theorem iteratedIdeal_stable (σ : K ≃ₐ[k] K) (z : K ⊗[k] FiberRing H F k)
    (hz : z ∈ (ideal H F K).comap (iteratedFiberEquiv H F k K).toAlgHom.toRingHom) :
    FrobeniusDescent.tensorCoefficients σ z ∈
      (ideal H F K).comap (iteratedFiberEquiv H F k K).toAlgHom.toRingHom := by
  change iteratedFiberEquiv H F k K (FrobeniusDescent.tensorCoefficients σ z) ∈ ideal H F K
  rw [iteratedFiberEquiv_twist]
  exact (fiberEquiv_mem_ideal H F (σ.restrictScalars A) _).mpr hz

/-- Contraction agrees through the literal tensor comparison. -/
theorem iteratedIdeal_contraction :
    ((ideal H F K).comap (iteratedFiberEquiv H F k K).toAlgHom.toRingHom).comap
      (Algebra.TensorProduct.includeRight : FiberRing H F k →ₐ[k]
        K ⊗[k] FiberRing H F k).toRingHom = descendedIdeal H F k K := by
  rw [Ideal.comap_comap, iteratedFiberEquiv_includeRight]
  rfl

/-- Effective finite-field descent of the full reduction center's ideal. -/
theorem descendedIdeal_map [Fintype k] [Algebra.IsAlgebraic k K] :
    (descendedIdeal H F k K).map (residueFiberMap H F k K).toRingHom = ideal H F K := by
  let e := iteratedFiberEquiv H F k K
  let I := (ideal H F K).comap e.toAlgHom.toRingHom
  have hs := iteratedIdeal_stable H F k K
    (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
  have hd := FrobeniusDescent.ideal_frobenius_descent I hs
  have hm := congrArg (fun J => J.map e.toAlgHom.toRingHom) hd
  dsimp only [I] at hm
  rw [Ideal.map_map, Ideal.comap_comap, iteratedFiberEquiv_includeRight] at hm
  change (descendedIdeal H F k K).map (residueFiberMap H F k K).toRingHom =
    I.map e.toAlgHom.toRingHom at hm
  rw [Ideal.map_comap_of_surjective e.toAlgHom.toRingHom e.surjective] at hm
  exact hm

/-- Radicality descends by literal ideal contraction. -/
theorem descendedIdeal_isRadical : (descendedIdeal H F k K).IsRadical :=
  (ideal_isRadical H F K).comap _

/-- Coordinate ring over the residue base, retaining the contraction. -/
abbrev DescendedCenterRing := FiberRing H F k ⧸ descendedIdeal H F k K

/-- Its literal quotient coordinates over the residue base. -/
def descendedQuotient : FiberRing H F k →ₐ[k] DescendedCenterRing H F k K :=
  Ideal.Quotient.mkₐ k (descendedIdeal H F k K)

instance descendedCenterReduced : IsReduced (DescendedCenterRing H F k K) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (descendedIdeal_isRadical H F k K)

local instance effectiveCenterCommRing : CommRing (CenterRing H F K) :=
  Ideal.Quotient.commRing _
local instance effectiveDescendedCenterCommRing : CommRing (DescendedCenterRing H F k K) :=
  Ideal.Quotient.commRing _

/-- The same scalar-extended full-family center is the base change of
this contracted residue quotient. No ideal formation certificate is a parameter. -/
def descendedCenterBaseChangeEquiv [Fintype k] [Algebra.IsAlgebraic k K] :
    K ⊗[k] DescendedCenterRing H F k K ≃ₐ[K] CenterRing H F K := by
  let e := iteratedFiberEquiv H F k K
  let I := (ideal H F K).comap e.toAlgHom.toRingHom
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  have stable := iteratedIdeal_stable H F k K σ
  let qeq := FrobeniusDescent.quotientTensorEquiv σ
    (fun a ha => FrobeniusDescent.pow_card_fixed k a ha) I stable
  have hc := iteratedIdeal_contraction H F k K
  change I.comap (Algebra.TensorProduct.includeRight : FiberRing H F k →ₐ[k]
    K ⊗[k] FiberRing H F k).toRingHom = descendedIdeal H F k K at hc
  rw [hc] at qeq
  exact qeq.trans (Ideal.quotientEquivAlg I (ideal H F K) e
    (Ideal.map_comap_of_surjective e.toAlgHom.toRingHom e.surjective (ideal H F K)).symm)

instance descendedCenterFiniteType [IsDomain A] [IsFractionRing A F] :
    Algebra.FiniteType k (DescendedCenterRing H F k K) := inferInstance

instance descendedCenterNontrivial [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] :
    Nontrivial (DescendedCenterRing H F k K) := by
  let ev := (evaluation H F K (identityLift H F K)).toRingHom.comp
    (residueFiberMap H F k K).toRingHom
  let f : DescendedCenterRing H F k K →+* K := Ideal.Quotient.lift _ ev (by
    intro r hr
    exact (mem_ideal H F K _).mp hr (identityLift H F K))
  exact f.domain_nontrivial

/-- The residue-valued evaluation ideal contains this contraction. This is only
an inclusion; rational points are not assumed to detect the geometric center. -/
theorem descendedIdeal_le_residueIdeal : descendedIdeal H F k K ≤ ideal H F k :=
  fun _ hr => fiberMap_ideal_reflects H F (IsScalarTower.toAlgHom A k K) hr

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction


namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- The residue map supplies the scalar tower, and effective ideal
formation is proved over its canonical ambient algebraic closure. -/
theorem geometricEtaleCenterIdeal_descends (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
        (fun _ => rfl)
    (descendedIdeal L.gram F κ (AlgebraicClosure κ)).map
      (residueFiberMap L.gram F κ (AlgebraicClosure κ)).toRingHom =
      ideal L.gram F (AlgebraicClosure κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
      (fun _ => rfl)
  exact descendedIdeal_map L.gram F κ (AlgebraicClosure κ)

/-- The geometric center quotient is the base change of the source
residue contraction quotient, with scalar actions derived from D.reduction. -/
def geometricEtaleCenterBaseChangeEquiv (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
        (fun _ => rfl)
    letI : CommRing (FiberRing L.gram F κ) := Algebra.TensorProduct.instCommRing
    letI : CommRing (DescendedCenterRing L.gram F κ (AlgebraicClosure κ)) :=
      Ideal.Quotient.commRing _
    letI : CommRing (CenterRing L.gram F (AlgebraicClosure κ)) := Ideal.Quotient.commRing _
    (AlgebraicClosure κ) ⊗[κ] DescendedCenterRing L.gram F κ (AlgebraicClosure κ) ≃ₐ[AlgebraicClosure κ]
      CenterRing L.gram F (AlgebraicClosure κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
      (fun _ => rfl)
  letI : CommRing (FiberRing L.gram F κ) := Algebra.TensorProduct.instCommRing
  letI : CommRing (DescendedCenterRing L.gram F κ (AlgebraicClosure κ)) :=
    Ideal.Quotient.commRing _
  letI : CommRing (CenterRing L.gram F (AlgebraicClosure κ)) := Ideal.Quotient.commRing _
  exact descendedCenterBaseChangeEquiv L.gram F κ (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
