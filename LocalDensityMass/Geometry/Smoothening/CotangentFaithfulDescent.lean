import LocalDensityMass.Foundations.GroupCentres.AffineDescendedCenterBaseChange
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Faithful field extension reflects the conormal relations of a
presentation. The induced first cotangent homology map is injective, so smooth
scalar extension kills the homology obstruction. -/
noncomputable section
open scoped TensorProduct
open TensorProduct
namespace LocalDensityMass
namespace CotangentFaithfulDescent
universe u v w
variable {k : Type u} [Field k] (K : Type v) [Field K] [Algebra k K]
variable {S : Type w} [CommRing S] [Algebra k S]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Field extension is faithful on the right tensor algebra, including zero rings. -/
theorem rightTensor_faithfullyFlat (P : Type*) [CommRing P] [Algebra k P] :
    Module.FaithfullyFlat P (K ⊗[k] P) := by
  let e : K ⊗[k] P ≃ₐ[P] P ⊗[k] K :=
    { __ := Algebra.TensorProduct.comm k K P, commutes' := fun _ => rfl }
  exact Module.FaithfullyFlat.of_linearEquiv P (P ⊗[k] K) e.toLinearEquiv

variable (P : Algebra.Extension k S)
/-- Literal scalar extension of the presentation, retaining both structure maps. -/
def presentationMap : P.Hom (P.baseChange (T := K)) where
  toRingHom := Algebra.TensorProduct.includeRight.toRingHom
  toRingHom_algebraMap x := by
    change 1 ⊗ₜ[k] algebraMap k P.Ring x = algebraMap K (K ⊗[k] P.Ring) (algebraMap k K x)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
    rfl
  algebraMap_toRingHom x := by
    change (Algebra.TensorProduct.map (.id K K) (IsScalarTower.toAlgHom k P.Ring S))
      (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] algebraMap P.Ring S x
    simp

/-- The extended presentation kernel is exactly the extended kernel. -/
theorem kernel_map :
    P.ker.map (algebraMap P.Ring (K ⊗[k] P.Ring)) = (P.baseChange (T := K)).ker := by
  let e : RingHom.ker (Algebra.TensorProduct.map (.id K K)
      (IsScalarTower.toAlgHom k P.Ring S)) ≃ₗ[K ⊗[k] P.Ring]
      (K ⊗[k] P.Ring) ⊗[P.Ring] P.ker :=
    Algebra.kerTensorProductMapIdToAlgHomEquiv k P.Ring S K P.algebraMap_surjective
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change (Algebra.TensorProduct.map (.id K K) (IsScalarTower.toAlgHom k P.Ring S))
      (1 ⊗ₜ[k] x) = 0
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply]
    change 1 ⊗ₜ[k] (algebraMap P.Ring S x) = 0
    rw [show algebraMap P.Ring S x = 0 from hx, tmul_zero]
  · intro x hx
    let y : RingHom.ker (Algebra.TensorProduct.map (.id K K)
      (IsScalarTower.toAlgHom k P.Ring S)) := ⟨x, hx⟩
    have he : ∀ z, (e.symm z).val ∈ P.ker.map (algebraMap P.Ring (K ⊗[k] P.Ring)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simpa using Ideal.add_mem _ ha hb
      | tmul a b =>
        induction a using TensorProduct.inductionOn with
        | add a a' ha hb => simpa [add_tmul] using Ideal.add_mem _ ha hb
        | tmul c d =>
          rw [Algebra.kerTensorProductMapIdToAlgHomEquiv_symm_apply]
          change c ⊗ₜ[k] (d * b.val) ∈ _
          have hb := Ideal.mem_map_of_mem (algebraMap P.Ring (K ⊗[k] P.Ring)) b.property
          have hm := Ideal.mul_mem_left _ (c ⊗ₜ[k] d) hb
          change (c ⊗ₜ[k] d) * (1 ⊗ₜ[k] b.val) ∈ _ at hm
          simpa [Algebra.TensorProduct.tmul_mul_tmul] using hm
    simpa only [e.symm_apply_apply] using he (e y)

/-- Ideal-square relations are reflected, giving injectivity on conormals. -/
theorem cotangentMap_injective :
    Function.Injective (Algebra.Extension.Cotangent.map (presentationMap K P)) := by
  letI := rightTensor_faithfullyFlat (k := k) K P.Ring
  apply (Algebra.Extension.Cotangent.map (presentationMap K P)).ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  have hm : algebraMap P.Ring (K ⊗[k] P.Ring) a.val ∈ (P.baseChange (T := K)).ker ^ 2 := by
    rw [LinearMap.mem_ker, Algebra.Extension.Cotangent.map_mk] at hx
    exact (Algebra.Extension.Cotangent.mk_eq_zero_iff
      (P := P.baseChange (T := K)) _).mp hx
  have hp : (P.baseChange (T := K)).ker ^ 2 =
      (P.ker ^ 2).map (algebraMap P.Ring (K ⊗[k] P.Ring)) :=
    (congrArg (fun I : Ideal (K ⊗[k] P.Ring) => I ^ 2) (kernel_map K P).symm).trans
      (Ideal.map_pow (algebraMap P.Ring (K ⊗[k] P.Ring)) P.ker 2).symm
  have hm' : algebraMap P.Ring (K ⊗[k] P.Ring) a.val ∈
      (P.ker ^ 2).map (algebraMap P.Ring (K ⊗[k] P.Ring)) :=
    (congrArg (fun I : Ideal (K ⊗[k] P.Ring) =>
      algebraMap P.Ring (K ⊗[k] P.Ring) a.val ∈ I) hp).mp hm
  have ha : a.val ∈ P.ker ^ 2 := by
    have he := Ideal.comap_map_eq_self_of_faithfullyFlat (B := K ⊗[k] P.Ring) (P.ker ^ 2)
    rw [← he]
    exact hm'
  exact (Algebra.Extension.Cotangent.mk_eq_zero_iff a).mpr ha

/-- The induced first homology map is injective. -/
theorem h1Map_injective :
    Function.Injective (Algebra.Extension.H1Cotangent.map (presentationMap K P)) := by
  intro x y h
  apply Subtype.ext
  apply cotangentMap_injective K P
  exact congrArg Subtype.val h

/-- Smooth scalar extension annihilates first cotangent homology over the field. -/
theorem h1_subsingleton [Algebra.FormallySmooth K (K ⊗[k] S)] :
    Subsingleton (Algebra.H1Cotangent k S) := by
  let P := (Algebra.Generators.self k S).toExtension
  letI : Algebra.FormallySmooth k P.Ring := inferInstanceAs
    (Algebra.FormallySmooth k (MvPolynomial S k))
  letI : Algebra.FormallySmooth K (P.baseChange (T := K)).Ring := inferInstanceAs
    (Algebra.FormallySmooth K (K ⊗[k] P.Ring))
  haveI : Subsingleton (P.baseChange (T := K)).H1Cotangent :=
    (P.baseChange (T := K)).equivH1CotangentOfFormallySmooth.injective.subsingleton
  haveI : Subsingleton P.H1Cotangent := (h1Map_injective K P).subsingleton
  exact P.equivH1CotangentOfFormallySmooth.symm.injective.subsingleton

end CotangentFaithfulDescent
end LocalDensityMass

namespace LocalDensityMass.AffineEtaleReduction.Descended.CenterGroup
open CategoryTheory AlgebraicGeometry
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
local instance descentContractedCommRing : CommRing (DescendedCenterRing (A := A) R k K) :=
  Ideal.Quotient.commRing _

/-- Faithful extension annihilates the same contracted center's first homology. -/
theorem h1_subsingleton [Algebra.FiniteType A R] [IsAlgClosed K] :
    Subsingleton (Algebra.H1Cotangent k (DescendedCenterRing (A := A) R k K)) := by
  let C := DescendedCenterRing (A := A) R k K
  letI : CommRing C := Ideal.Quotient.commRing _
  letI : Algebra.Smooth K (K ⊗[k] C) := baseChange_algebra_smooth (A := A) R k K
  exact CotangentFaithfulDescent.h1_subsingleton (k := k) K

/-- The residue-contracted full-family center is smooth over its residue field. -/
theorem algebra_smooth [Algebra.FiniteType A R] [IsAlgClosed K] :
    Algebra.Smooth k (DescendedCenterRing (A := A) R k K) :=
  (smooth_iff_h1 (A := A) R k K).mpr (h1_subsingleton (A := A) R k K)

/-- Smoothness of the existing contracted center projection over Spec k. -/
theorem projection_smooth [Algebra.FiniteType A R] [IsAlgClosed K] :
    AlgebraicGeometry.Smooth (centerObject (A := A) R k K).hom := by
  letI := algebra_smooth (A := A) R k K
  change AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom
    (algebraMap k (DescendedCenterRing (A := A) R k K))))
  exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

end LocalDensityMass.AffineEtaleReduction.Descended.CenterGroup

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage derives residue-center smoothness, with no homology witness. -/
theorem geometricDilatationStage_descendedCenter_smooth
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let C := DescendedCenterRing (A := A) G.carrier κ (AlgebraicClosure κ)
    letI : CommRing C := Ideal.Quotient.commRing _
    Algebra.Smooth κ C := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.algebra_smooth (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)

/-- The source contracted-center scheme projection is smooth over κ. -/
theorem geometricDilatationStage_descendedCenterProjection_smooth
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    AlgebraicGeometry.Smooth
      (Descended.CenterGroup.centerObject (A := A) G.carrier κ (AlgebraicClosure κ)).hom := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.projection_smooth (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
