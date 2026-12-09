import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingInvariantKernel
import LocalDensityMass.Geometry.Kernel.Quotients.RightInvariantAffineKernel
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingPrimitiveEquivalence
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingUnipotence
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.FlatDescent.AffineRegularFunctionDescent

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.PrimitiveEnvelopingInvariantInjection
open PrimitiveFrobeniusCoordinates PrimitiveEnvelopingEvaluation
universe u
variable {k : Type u} [Field k] [CharP k 2]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
local instance coordinateGroup : GrpObj (AffineEtaleReduction.affine (A := k)
    (NaiveOrthogonal.globalRing E)) := AffineFieldFlat.coordinateGroup E
local instance nativeHopf : HopfAlgebra k (NaiveOrthogonal.globalRing E) :=
  AffineHopf.hopf (NaiveOrthogonal.globalRing E)
local instance nativeAlgebra : Algebra k (NaiveOrthogonal.globalRing E) :=
  (nativeHopf E).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance envelopingGroup : GrpObj (AffineEtaleReduction.affine (A := k)
    (CoordinateAlgebra k (NaiveOrthogonal.globalRing E))) :=
  FrobeniusEnvelopingGroup.group k (Carrier k (NaiveOrthogonal.globalRing E))
    (frobenius k (NaiveOrthogonal.globalRing E))

/-- Canonical Γ-Spec map followed by the evaluation. -/
def canonical : E ⟶ AffineEtaleReduction.affine (A := k)
    (CoordinateAlgebra k (NaiveOrthogonal.globalRing E)) :=
  (ComponentAffine.globalIso E).hom ≫ affineMap k (NaiveOrthogonal.globalRing E)

/-- The entire coordinate map is the same evaluation. -/
theorem coordinates : NaiveOrthogonal.affineOverHomEquiv
    (CoordinateAlgebra k (NaiveOrthogonal.globalRing E)) E (canonical E) =
      evaluation k (NaiveOrthogonal.globalRing E) := by
  have h := ComponentAffine.coordinates_spec_comp
    (CoordinateAlgebra k (NaiveOrthogonal.globalRing E)) (NaiveOrthogonal.globalRing E) E
    (ComponentAffine.globalIso E).hom (evaluation k (NaiveOrthogonal.globalRing E))
  rw [AffineRegularFunctionDescent.globalIso_coordinates] at h
  exact h.trans (show (AlgHom.id k (NaiveOrthogonal.globalRing E)).comp
    (evaluation k (NaiveOrthogonal.globalRing E)) = evaluation k (NaiveOrthogonal.globalRing E) from rfl)

/-- Counit triangle,proved on the same primitive generators. -/
theorem evaluation_counit : (Bialgebra.counitAlgHom k (NaiveOrthogonal.globalRing E)).comp
    (evaluation k (NaiveOrthogonal.globalRing E)) =
      FrobeniusEnvelopingGroup.epsilon k (Carrier k (NaiveOrthogonal.globalRing E))
        (frobenius k (NaiveOrthogonal.globalRing E)) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k) (frobenius k (NaiveOrthogonal.globalRing E))
  intro r
  change (Bialgebra.counitAlgHom k (NaiveOrthogonal.globalRing E))
    (evaluation k (NaiveOrthogonal.globalRing E) (FrobeniusEnvelopingAlgebra.generator k _
      (frobenius k (NaiveOrthogonal.globalRing E)) r)) = _
  rw [PrimitiveEnvelopingEvaluation.evaluation_generator,FrobeniusEnvelopingGroup.epsilon_generator]
  exact r.property.counit_eq_zero

/-- Scalarity of the invariant algebra supplies whole evaluation
injection via kernel invariants. No quotient FF premise. -/
theorem injective (hs : Function.Surjective (algebraMap k (RightInvariantAffine.invariants (canonical E)))) :
    Function.Injective (evaluation k (NaiveOrthogonal.globalRing E)) := by
  apply FrobeniusEnvelopingInvariantKernel.injective_of_coinvariant_kernel
    (frobenius k (NaiveOrthogonal.globalRing E)) (evaluation k (NaiveOrthogonal.globalRing E))
    (Bialgebra.comulAlgHom k (NaiveOrthogonal.globalRing E))
    (Bialgebra.counitAlgHom k (NaiveOrthogonal.globalRing E))
    (PrimitiveEnvelopingPrimitiveEquivalence.evaluation_comul k (NaiveOrthogonal.globalRing E))
    (evaluation_counit E) (Module.Free.chooseBasis k (Carrier k (NaiveOrthogonal.globalRing E)))
    (frobenius_smul k (NaiveOrthogonal.globalRing E))
  intro x he hx
  apply RightInvariantAffine.coinvariant_kernel_zero
    (CoordinateAlgebra k (NaiveOrthogonal.globalRing E)) (canonical E) hs
    (Bialgebra.counitAlgHom k (NaiveOrthogonal.globalRing E)) x
  · exact (congrArg (fun g : CoordinateAlgebra k (NaiveOrthogonal.globalRing E) →ₐ[k]
      NaiveOrthogonal.globalRing E => g x) (coordinates E)).trans he
  · have hd : AffineEtaleReduction.comultiplication (A := k)
        (CoordinateAlgebra k (NaiveOrthogonal.globalRing E)) =
        FrobeniusEnvelopingGroup.delta k (Carrier k (NaiveOrthogonal.globalRing E))
          (frobenius k (NaiveOrthogonal.globalRing E)) :=
      FrobeniusEnvelopingUnipotence.extracted_delta (frobenius k (NaiveOrthogonal.globalRing E))
    rw [coordinates,hd]
    exact hx
end LocalDensityMass.PrimitiveEnvelopingInvariantInjection
