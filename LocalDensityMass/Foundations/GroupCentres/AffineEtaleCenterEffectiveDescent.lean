import LocalDensityMass.Foundations.GroupCentres.AffineEtaleCenterDescent

/-! Effective descent of the same geometric full-family ideal to its contraction
in the residue fiber. No comparison with the residue-valued evaluation
ideal, arbitrary-extension formation, or smoothening is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable [CategoryTheory.GrpObj (affine (A := A) R)]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K]
local instance effectiveBaseCommRing : CommRing (FiberRing (A := A) R k) :=
  Algebra.TensorProduct.instCommRing
local instance effectiveExtensionCommRing : CommRing (FiberRing (A := A) R K) :=
  Algebra.TensorProduct.instCommRing
local instance effectiveIteratedCommRing : CommRing (K ⊗[k] FiberRing (A := A) R k) :=
  Algebra.TensorProduct.instCommRing

/-- Literal coefficient inclusion from the residue fiber into its extension. -/
def residueFiberMap : FiberRing (A := A) R k →ₐ[A] FiberRing (A := A) R K :=
  fiberMap R (IsScalarTower.toAlgHom A k K)

/-- The tensor-associativity/base-change comparison, as a K-algebra map. -/
def iteratedFiberEquiv : K ⊗[k] FiberRing (A := A) R k ≃ₐ[K] FiberRing (A := A) R K :=
  Algebra.TensorProduct.cancelBaseChange A k K K R

omit [CategoryTheory.GrpObj (affine (A := A) R)] in
@[simp] theorem iteratedFiberEquiv_tmul (a : K) (b : k) (r : R) :
    iteratedFiberEquiv (A := A) R k K (a ⊗ₜ[k] (b ⊗ₜ[A] r)) = (b • a) ⊗ₜ[A] r := rfl

omit [CategoryTheory.GrpObj (affine (A := A) R)] in
/-- Base coefficients are included by the literal residue scalar map. -/
theorem iteratedFiberEquiv_includeRight :
    (iteratedFiberEquiv (A := A) R k K).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight : FiberRing (A := A) R k →ₐ[k]
        K ⊗[k] FiberRing (A := A) R k).toRingHom = (residueFiberMap (A := A) R k K).toRingHom :=
  FrobeniusDescent.cancelBaseChange_includeRight R

omit [CategoryTheory.GrpObj (affine (A := A) R)] in
/-- Coefficient twisting commutes with the literal iterated tensor comparison. -/
theorem iteratedFiberEquiv_twist (σ : K ≃ₐ[k] K) (z : K ⊗[k] FiberRing (A := A) R k) :
    iteratedFiberEquiv (A := A) R k K (FrobeniusDescent.tensorCoefficients σ z) =
      fiberEquiv R (σ.restrictScalars A) (iteratedFiberEquiv (A := A) R k K z) :=
  FrobeniusDescent.cancelBaseChange_twist R σ z

/-- The descended ideal is the geometric ideal's contraction. It is not
being defined as the ideal tested only on residue-field-valued points. -/
def descendedIdeal : Ideal (FiberRing (A := A) R k) :=
  (ideal (A := A) R K).comap (residueFiberMap (A := A) R k K).toRingHom

/-- The literal iterated ideal inherits stability from the full-family ideal. -/
theorem iteratedIdeal_stable (σ : K ≃ₐ[k] K) (z : K ⊗[k] FiberRing (A := A) R k)
    (hz : z ∈ (ideal (A := A) R K).comap (iteratedFiberEquiv (A := A) R k K).toAlgHom.toRingHom) :
    FrobeniusDescent.tensorCoefficients σ z ∈
      (ideal (A := A) R K).comap (iteratedFiberEquiv (A := A) R k K).toAlgHom.toRingHom := by
  change iteratedFiberEquiv (A := A) R k K (FrobeniusDescent.tensorCoefficients σ z) ∈ ideal (A := A) R K
  rw [iteratedFiberEquiv_twist]
  exact (fiberEquiv_mem_ideal (A := A) R (σ.restrictScalars A) _).mpr hz

/-- Contraction agrees through the literal tensor comparison. -/
theorem iteratedIdeal_contraction :
    ((ideal (A := A) R K).comap (iteratedFiberEquiv (A := A) R k K).toAlgHom.toRingHom).comap
      (Algebra.TensorProduct.includeRight : FiberRing (A := A) R k →ₐ[k]
        K ⊗[k] FiberRing (A := A) R k).toRingHom = descendedIdeal (A := A) R k K := by
  rw [Ideal.comap_comap, iteratedFiberEquiv_includeRight]
  rfl

/-- Effective finite-field descent of the full reduction center's ideal. -/
theorem descendedIdeal_map [Fintype k] [Algebra.IsAlgebraic k K] :
    (descendedIdeal (A := A) R k K).map (residueFiberMap (A := A) R k K).toRingHom = ideal (A := A) R K := by
  let e := iteratedFiberEquiv (A := A) R k K
  let I := (ideal (A := A) R K).comap e.toAlgHom.toRingHom
  have hs := iteratedIdeal_stable (A := A) R k K
    (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
  have hd := FrobeniusDescent.ideal_frobenius_descent I hs
  have hm := congrArg (fun J => J.map e.toAlgHom.toRingHom) hd
  dsimp only [I] at hm
  rw [Ideal.map_map, Ideal.comap_comap, iteratedFiberEquiv_includeRight] at hm
  change (descendedIdeal (A := A) R k K).map (residueFiberMap (A := A) R k K).toRingHom =
    I.map e.toAlgHom.toRingHom at hm
  rw [Ideal.map_comap_of_surjective e.toAlgHom.toRingHom e.surjective] at hm
  exact hm

/-- Radicality descends by literal ideal contraction. -/
theorem descendedIdeal_isRadical : (descendedIdeal (A := A) R k K).IsRadical :=
  (ideal_isRadical R K).comap _

/-- Coordinate ring over the residue base, retaining the contraction. -/
abbrev DescendedCenterRing := FiberRing (A := A) R k ⧸ descendedIdeal (A := A) R k K

/-- Its literal quotient coordinates over the residue base. -/
def descendedQuotient : FiberRing (A := A) R k →ₐ[k] DescendedCenterRing (A := A) R k K :=
  Ideal.Quotient.mkₐ k (descendedIdeal (A := A) R k K)

instance descendedCenterReduced : IsReduced (DescendedCenterRing (A := A) R k K) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (descendedIdeal_isRadical (A := A) R k K)

local instance effectiveCenterCommRing : CommRing (CenterRing (A := A) R K) :=
  Ideal.Quotient.commRing _
local instance effectiveDescendedCenterCommRing : CommRing (DescendedCenterRing (A := A) R k K) :=
  Ideal.Quotient.commRing _

/-- The same scalar-extended full-family center is the base change of
this contracted residue quotient. No ideal formation certificate is a parameter. -/
def descendedCenterBaseChangeEquiv [Fintype k] [Algebra.IsAlgebraic k K] :
    K ⊗[k] DescendedCenterRing (A := A) R k K ≃ₐ[K] CenterRing (A := A) R K := by
  let e := iteratedFiberEquiv (A := A) R k K
  let I := (ideal (A := A) R K).comap e.toAlgHom.toRingHom
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  have stable := iteratedIdeal_stable (A := A) R k K σ
  let qeq := FrobeniusDescent.quotientTensorEquiv σ
    (fun a ha => FrobeniusDescent.pow_card_fixed k a ha) I stable
  have hc := iteratedIdeal_contraction (A := A) R k K
  change I.comap (Algebra.TensorProduct.includeRight : FiberRing (A := A) R k →ₐ[k]
    K ⊗[k] FiberRing (A := A) R k).toRingHom = descendedIdeal (A := A) R k K at hc
  rw [hc] at qeq
  exact qeq.trans (Ideal.quotientEquivAlg I (ideal (A := A) R K) e
    (Ideal.map_comap_of_surjective e.toAlgHom.toRingHom e.surjective (ideal (A := A) R K)).symm)

instance descendedCenterFiniteType [Algebra.FiniteType A R] :
    Algebra.FiniteType k (DescendedCenterRing (A := A) R k K) := inferInstance

instance descendedCenterNontrivial :
    Nontrivial (DescendedCenterRing (A := A) R k K) := by
  let ev := (evaluation R K (identityLift (A := A) R K)).toRingHom.comp
    (residueFiberMap (A := A) R k K).toRingHom
  let f : DescendedCenterRing (A := A) R k K →+* K := Ideal.Quotient.lift _ ev (by
    intro r hr
    exact (mem_ideal (A := A) R K _).mp hr (identityLift (A := A) R K))
  exact f.domain_nontrivial

/-- The residue-valued evaluation ideal contains this contraction. This is only
an inclusion; rational points are not assumed to detect the geometric center. -/
theorem descendedIdeal_le_residueIdeal : descendedIdeal (A := A) R k K ≤ ideal (A := A) R k :=
  fun _ hr => fiberMap_ideal_reflects R (IsScalarTower.toAlgHom A k K) hr

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
  (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
attribute [local instance] Over.cartesianMonoidalCategory
local instance nextDescentBaseCommRing : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _

/-- The first saturated group's next ideal extends its residue contraction. -/
theorem nextCenterIdeal_descends :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    (AffineEtaleReduction.descendedIdeal (A := A) (Ring H F k K π) k K).map
      (AffineEtaleReduction.residueFiberMap (A := A) (Ring H F k K π) k K).toRingHom =
        AffineEtaleReduction.ideal (A := A) (Ring H F k K π) K := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.descendedIdeal_map (A := A) (Ring H F k K π) k K

/-- Its same next geometric quotient is a base change, with group input derived. -/
def nextCenterBaseChangeEquiv :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    letI : CommRing (AffineEtaleReduction.DescendedCenterRing (A := A) (Ring H F k K π) k K) :=
      Ideal.Quotient.commRing _
    letI : CommRing (AffineEtaleReduction.CenterRing (A := A) (Ring H F k K π) K) :=
      Ideal.Quotient.commRing _
    K ⊗[k] AffineEtaleReduction.DescendedCenterRing (A := A) (Ring H F k K π) k K ≃ₐ[K]
      AffineEtaleReduction.CenterRing (A := A) (Ring H F k K π) K := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  letI : CommRing (AffineEtaleReduction.DescendedCenterRing (A := A) (Ring H F k K π) k K) :=
    Ideal.Quotient.commRing _
  letI : CommRing (AffineEtaleReduction.CenterRing (A := A) (Ring H F k K π) K) :=
    Ideal.Quotient.commRing _
  exact AffineEtaleReduction.descendedCenterBaseChangeEquiv (A := A) (Ring H F k K π) k K

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- Reduction/scalar actions derive exact next-stage geometric ideal descent. -/
theorem geometricNextCenterIdeal_descends (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
      Ideal.Quotient.commRing _
    letI : GrpObj (AffineEtaleReduction.affine (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
        L.geometricFullCenterDilatationGroup D
    (AffineEtaleReduction.descendedIdeal (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)).map
      (AffineEtaleReduction.residueFiberMap (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)).toRingHom =
        AffineEtaleReduction.ideal (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) (AlgebraicClosure κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  exact AffineEtaleReduction.descendedIdeal_map (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)

/-- The next geometric quotient descends over the residue field. -/
def geometricNextCenterBaseChangeEquiv (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
      Ideal.Quotient.commRing _
    letI : GrpObj (AffineEtaleReduction.affine (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
        L.geometricFullCenterDilatationGroup D
    letI : CommRing (AffineEtaleReduction.DescendedCenterRing (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)) :=
      Ideal.Quotient.commRing _
    letI : CommRing (AffineEtaleReduction.CenterRing (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) (AlgebraicClosure κ)) :=
      Ideal.Quotient.commRing _
    (AlgebraicClosure κ) ⊗[κ] AffineEtaleReduction.DescendedCenterRing (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ) ≃ₐ[AlgebraicClosure κ]
      AffineEtaleReduction.CenterRing (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) (AlgebraicClosure κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  letI : CommRing (AffineEtaleReduction.DescendedCenterRing (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)) :=
    Ideal.Quotient.commRing _
  letI : CommRing (AffineEtaleReduction.CenterRing (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) (AlgebraicClosure κ)) :=
    Ideal.Quotient.commRing _
  exact AffineEtaleReduction.descendedCenterBaseChangeEquiv (A := A) (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)
end LocalDensityMass.BasedLattice
