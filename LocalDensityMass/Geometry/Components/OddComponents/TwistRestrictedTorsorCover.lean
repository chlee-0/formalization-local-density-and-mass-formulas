import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedQuadraticTrivialization
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The descended complement quotient has a quadratic receiving point. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

private def restrictedCoverCoordinates
    {k B H T : Type u} [CommRing k] [CommRing B] [CommRing H] [CommRing T]
    [Algebra k B] [Algebra k H] [Algebra k T]
    (ε : H →ₐ[k] k) (w : (B ⊗[k] T) ≃ₐ[k] B ⊗[k] H) : T →ₐ[k] B :=
  (Algebra.TensorProduct.lift (AlgHom.id k B) ((Algebra.ofId k B).comp ε)
    (fun _ _ => Commute.all _ _)).comp (w.toAlgHom.comp Algebra.TensorProduct.includeRight)

private theorem restrictedCoverProjection_flat_surjective
    {k B T : Type u} [Field k] [CommRing B] [CommRing T]
    [Algebra k B] [Algebra k T] [Nontrivial B] (p : T →ₐ[k] B) :
    Flat (AffineEtaleReduction.affine (A := k) T).hom ∧
      Surjective (AffineEtaleReduction.affine (A := k) T).hom := by
  letI : Nontrivial T := p.toRingHom.domain_nontrivial
  letI : Module.FaithfullyFlat k T := inferInstance
  exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k T))).mpr
    ((RingHom.faithfullyFlat_algebraMap_iff).mpr inferInstance)

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance coverIdentityRing : CommRing Q := inferInstance
local instance coverIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 600000 in
private def twistRestrictedCoverBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : Module.FaithfullyFlat A (TwistRing τ) := twistRing_faithfullyFlat τ
  letI : Nontrivial Bκ := inferInstance
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) Q) :=
    (multiHyperbolicSum D L t).identityKernelGroup D m
  let ε := AffineEtaleReduction.counit (A := κ) Q
  let w := @twistRestrictedQuadraticTrivialization A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let p := restrictedCoverCoordinates ε (w hm hR)
    PProd.mk p (restrictedCoverProjection_flat_surjective p)

/-- Evaluate the placed splitting at the identity to give a quadratic point. -/
def twistRestrictedCoverCoordinates :=
  let binding := @twistRestrictedCoverBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).1

/-- The literal complement quotient has a flat surjective structure map. -/
def twistRestrictedTorsorSchemeFlatSurjective :=
  let binding := @twistRestrictedCoverBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2

end LocalDensityMass.BasedLattice
