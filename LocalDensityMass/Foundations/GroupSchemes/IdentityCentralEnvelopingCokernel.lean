import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingCokernel
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineNormalCokernel
import LocalDensityMass.Foundations.Representations.PrimitiveEnvelopingCharacterDetection
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralEnvelopingPrimitiveEquivalence

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance cokernelEnvelopingCokernelAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance cokernelEnvelopingCokernelAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance cokernelEnvelopingCokernelAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance
local instance initialCokernelHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance cokernelAlgebra : Algebra κ (L.identityCentralElementaryGamma D m hm) :=
  (L.identityCentralElementaryHopf D m hm).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance cokernelGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance cokernelAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
private def cokernelEnvelopingGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm))) :=
  FrobeniusEnvelopingGroup.group κ
    (PrimitiveFrobeniusCoordinates.Carrier κ (L.identityCentralElementaryGamma D m hm))
    (PrimitiveFrobeniusCoordinates.frobenius κ (L.identityCentralElementaryGamma D m hm))
private def cokernelEnvelopingAffine : IsAffine (AffineEtaleReduction.affine (A := κ)
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm))).left :=
  inferInstanceAs (IsAffine (Spec _))
private def cokernelMap :
    letI := L.cokernelEnvelopingGroup D m hm
    letI := L.cokernelEnvelopingAffine D m hm
    IsMonHom (L.identityCentralEnvelopingMap D m hm) := by
  letI := L.cokernelEnvelopingGroup D m hm
  letI := L.cokernelEnvelopingAffine D m hm
  exact (L.identityCentralEnvelopingMap_group_closed D m hm).1
local instance cokernelGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- Normality is derived from the same enveloping law,on every scheme test. -/
theorem identityCentralEnvelopingMap_image_normal
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.cokernelEnvelopingGroup D m hm
    letI := L.cokernelEnvelopingAffine D m hm
    letI := L.cokernelMap D m hm
    (GroupSchemeKernel.pointHom (L.identityCentralEnvelopingMap D m hm) X).range.Normal := by
  letI := L.cokernelEnvelopingGroup D m hm
  letI := L.cokernelEnvelopingAffine D m hm
  letI := L.cokernelMap D m hm
  exact @FrobeniusEnvelopingCommutativeGroup.image_normal κ
    (PrimitiveFrobeniusCoordinates.Carrier κ (L.identityCentralElementaryGamma D m hm))
    inferInstance inferInstance inferInstance inferInstance
    (PrimitiveFrobeniusCoordinates.frobenius κ (L.identityCentralElementaryGamma D m hm))
    (L.identityCentralElementaryObject D m hm) (L.identityCentralElementaryGroup D m hm)
    (L.identityCentralEnvelopingMap D m hm) (L.cokernelMap D m hm) X

/-- Whole right-invariant algebra inside Gamma(U(P(E))). -/
abbrev identityCentralEnvelopingCokernelAlgebra :=
  letI := L.cokernelEnvelopingGroup D m hm
  letI := L.cokernelEnvelopingAffine D m hm
  RightInvariantAffine.invariants (L.identityCentralEnvelopingMap D m hm)

def identityCentralEnvelopingCokernelObject : Over (NaiveOrthogonal.Base (A := κ)) :=
  letI := L.cokernelEnvelopingGroup D m hm
  letI := L.cokernelEnvelopingAffine D m hm
  RightInvariantAffine.object (L.identityCentralEnvelopingMap D m hm)

def identityCentralEnvelopingCokernelGroup : GrpObj (L.identityCentralEnvelopingCokernelObject D m hm) := by
  letI := L.cokernelEnvelopingGroup D m hm
  letI := L.cokernelEnvelopingAffine D m hm
  letI := L.cokernelMap D m hm
  exact RightInvariantAffine.group _ (L.identityCentralEnvelopingMap_image_normal D m hm)

local instance cokernelOwnGroup : GrpObj (L.identityCentralEnvelopingCokernelObject D m hm) :=
  L.identityCentralEnvelopingCokernelGroup D m hm

def identityCentralEnvelopingCokernelProjection :
    AffineEtaleReduction.affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (L.identityCentralElementaryGamma D m hm)) ⟶ L.identityCentralEnvelopingCokernelObject D m hm :=
  letI := L.cokernelEnvelopingGroup D m hm
  letI := L.cokernelEnvelopingAffine D m hm
  RightInvariantAffine.projection (L.identityCentralEnvelopingMap D m hm)

theorem identityCentralEnvelopingCokernelProjection_isMonHom :
    letI := L.cokernelEnvelopingGroup D m hm
    letI := L.cokernelEnvelopingAffine D m hm
    IsMonHom (L.identityCentralEnvelopingCokernelProjection D m hm) := by
  exact AffineCenter.centralEnvelopingCokernelProjection_isMonHom (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- The v_E is annihilated as a whole group morphism. -/
theorem identityCentralEnvelopingCokernelProjection_kills :
    L.identityCentralEnvelopingMap D m hm ≫ L.identityCentralEnvelopingCokernelProjection D m hm = 1 := by
  exact AffineCenter.centralEnvelopingCokernelProjection_kills (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- Affine group cokernel UP. No cokernel/factor/group hypothesis is supplied.
No assertion about nonaffine receivers or finite type/fppf quotient is made. -/
theorem identityCentralEnvelopingCokernel_universal :
    letI := L.cokernelEnvelopingGroup D m hm
    letI := L.cokernelEnvelopingAffine D m hm
    ∀ (Z : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj Z] [IsAffine Z.left]
      (g : AffineEtaleReduction.affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
        (L.identityCentralElementaryGamma D m hm)) ⟶ Z) [IsMonHom g],
      L.identityCentralEnvelopingMap D m hm ≫ g = 1 →
      ∃! a : L.identityCentralEnvelopingCokernelObject D m hm ⟶ Z,
        IsMonHom a ∧ L.identityCentralEnvelopingCokernelProjection D m hm ≫ a = g := by
  exact AffineCenter.centralEnvelopingCokernel_universal (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- The inclusion is injective and retains all coproduct and unit coefficients. -/
theorem identityCentralEnvelopingCokernel_coordinates :
    letI := L.cokernelEnvelopingGroup D m hm
    letI := L.cokernelEnvelopingAffine D m hm
    letI := L.cokernelMap D m hm
    letI := AffineFieldFlat.coordinateGroup (AffineEtaleReduction.affine (A := κ)
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm)))
    Function.Injective (L.identityCentralEnvelopingCokernelAlgebra D m hm).val ∧
    (Algebra.TensorProduct.map (L.identityCentralEnvelopingCokernelAlgebra D m hm).val
      (L.identityCentralEnvelopingCokernelAlgebra D m hm).val).comp
        (RightInvariantAffine.comultiplication (L.identityCentralEnvelopingMap D m hm)
          (L.identityCentralEnvelopingMap_image_normal D m hm)) =
      (RightInvariantAffine.ambientDelta (G := AffineEtaleReduction.affine (A := κ)
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm)))).comp
          (L.identityCentralEnvelopingCokernelAlgebra D m hm).val ∧
    RightInvariantAffine.unitAlgebra (L.identityCentralEnvelopingMap D m hm) =
      (AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing
        (AffineEtaleReduction.affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
          (L.identityCentralElementaryGamma D m hm))))).comp
            (L.identityCentralEnvelopingCokernelAlgebra D m hm).val := by
  exact AffineCenter.centralEnvelopingCokernel_coordinates (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- P(Q)=0 for the CONSTRUCTED same affine group cokernel,at character level. -/
theorem identityCentralEnvelopingCokernel_characters_zero
    (f : L.identityCentralEnvelopingCokernelObject D m hm ⟶ AdditiveGroupScheme.object κ) [IsMonHom f] : f = 1 := by
  have hf : IsMonHom f := inferInstance
  exact @AffineCenter.centralEnvelopingCokernel_characters_zero κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) f hf

/-- Cokernel is commutative on all scheme tests. -/
theorem identityCentralEnvelopingCokernel_point_comm
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p q : X ⟶ L.identityCentralEnvelopingCokernelObject D m hm) : p*q = q*p := by
  exact AffineCenter.centralEnvelopingCokernel_point_comm (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm) X p q

private def cokernelHopf : HopfAlgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityCentralEnvelopingCokernelAlgebra D m hm)) :=
    L.identityCentralEnvelopingCokernelGroup D m hm
  exact AffineHopf.hopf (k := κ) (L.identityCentralEnvelopingCokernelAlgebra D m hm)

/-- Every primitive of the cokernel coordinates is zero.
No supplied quotient/injection/triangle/primitive-free certificate is an input. -/
theorem identityCentralEnvelopingCokernel_primitives_zero :
    ∀ b : @PrimitiveFrobeniusCoordinates.Carrier κ (L.identityCentralEnvelopingCokernelAlgebra D m hm)
      inferInstance inferInstance (L.cokernelHopf D m hm), b = 0 := by
  exact AffineCenter.centralEnvelopingCokernel_primitives_zero (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

end LocalDensityMass.BasedLattice
