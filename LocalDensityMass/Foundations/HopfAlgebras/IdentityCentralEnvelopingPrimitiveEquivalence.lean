import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingPrimitiveEquivalence
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingPrimitiveEquivalence
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralEnvelopingPrimitiveRecovery

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance envelopingEnvelopingPrimitiveEquivalenceAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance envelopingEnvelopingPrimitiveEquivalenceAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance envelopingEnvelopingPrimitiveEquivalenceAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance equivalenceHopf : HopfAlgebra κ
    (L.identityCentralElementaryGamma D m hm) := L.identityCentralElementaryHopf D m hm
local instance equivalenceAlgebra : Algebra κ (L.identityCentralElementaryGamma D m hm) :=
  (L.identityCentralElementaryHopf D m hm).toHopfAlgebraStruct.toBialgebra.toAlgebra
private def equivalenceEnvelopingHopf : HopfAlgebra κ
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm)) :=
  FrobeniusEnvelopingHopf.hopf κ
    (PrimitiveFrobeniusCoordinates.Carrier κ (L.identityCentralElementaryGamma D m hm))
    (PrimitiveFrobeniusCoordinates.frobenius κ (L.identityCentralElementaryGamma D m hm))

/-- Same P(v_E) is a linear equivalence, respecting F.
This does not claim evaluation injectivity on nonprimitive elements. -/
theorem identityCentralEnveloping_primitive_equivalence :
    ∃ e : @PrimitiveFrobeniusCoordinates.Carrier κ
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm))
          inferInstance inferInstance (L.equivalenceEnvelopingHopf D m hm)
          ≃ₗ[κ] L.identityCentralPrimitives D m hm,
      (∀ x, (e x : L.identityCentralElementaryGamma D m hm) =
        L.identityCentralEnvelopingEvaluation D m hm x) ∧
      (∀ r, (e.symm r : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
          (L.identityCentralElementaryGamma D m hm)) =
        FrobeniusEnvelopingAlgebra.generator κ _ (L.identityCentralPrimitiveFrobenius D m hm) r) ∧
      (∀ x, e (@PrimitiveFrobeniusCoordinates.frobenius κ
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm))
          inferInstance inferInstance (L.equivalenceEnvelopingHopf D m hm) inferInstance x) =
        L.identityCentralPrimitiveFrobenius D m hm (e x)) := by
  exact AffineCenter.centralEnveloping_primitive_equivalence (L.reducedKernelIdentityObject D m hm)

/-- Every primitive of the same U(P(E)) killed by the same evaluation is zero.
The whole-algebra kernel is not asserted trivial. -/
theorem identityCentralEnveloping_primitive_kernel_zero
    (x : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm))
    (hx : FrobeniusEnvelopingGroup.delta κ (L.identityCentralPrimitives D m hm)
      (L.identityCentralPrimitiveFrobenius D m hm) x = 1 ⊗ₜ[κ] x + x ⊗ₜ[κ] 1)
    (he : L.identityCentralEnvelopingEvaluation D m hm x = 0) : x = 0 := by
  exact AffineCenter.centralEnveloping_primitive_kernel_zero (L.reducedKernelIdentityObject D m hm) x hx he

/-- The precise coordinate left-exactness comparison in Milne14.44. Quotient
B,j,injection and both whole coalgebra/unit triangles are explicit hypotheses;
no construction or triviality of a cokernel is smuggled into this theorem. -/
theorem lattice_identityCentralEnveloping_cokernel_primitives_zero
    (B : Type u) [CommRing B] [HopfAlgebra κ B]
    (j : B →ₐ[κ] PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (L.identityCentralElementaryGamma D m hm))
    (hj : Function.Injective j)
    (hδ : (FrobeniusEnvelopingGroup.delta κ (L.identityCentralPrimitives D m hm)
        (L.identityCentralPrimitiveFrobenius D m hm)).comp j =
      (Algebra.TensorProduct.map j j).comp (Bialgebra.comulAlgHom κ B))
    (hε : (PrimitiveEnvelopingEvaluation.evaluation κ
        (L.identityCentralElementaryGamma D m hm)).comp j =
      (Algebra.ofId κ (L.identityCentralElementaryGamma D m hm)).comp (Bialgebra.counitAlgHom κ B)) :
    ∀ b : PrimitiveFrobeniusCoordinates.Carrier κ B, b = 0 := by
  exact AffineCenter.centralEnveloping_cokernel_primitives_zero (L.reducedKernelIdentityObject D m hm) B j hj hδ hε

end LocalDensityMass.BasedLattice
