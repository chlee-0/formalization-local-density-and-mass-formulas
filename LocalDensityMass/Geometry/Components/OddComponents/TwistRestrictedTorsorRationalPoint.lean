import LocalDensityMass.Invariants.LangTorsor
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelLangSurjectivity
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedFiniteType
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedTorsorCover
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedQuadraticPairDescent
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedTorsorActionLaws

/-! The rational Lang point on the restricted twist torsor. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "S" => latticeTwistDescendedRing D L t m τ
local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m

local instance torsorLangIdentityRing : CommRing Q := inferInstance
local instance torsorLangIdentityAlgebra : Algebra κ Q := inferInstance

/-- The identity kernel with the canonical closure algebra and right tensor order. -/
private theorem restrictedLangKernel_canonical_connected :
    ConnectedSpace (PrimeSpectrum (Q ⊗[κ] AlgebraicClosure κ)) := by
  letI : ConnectedSpace (PrimeSpectrum (AlgebraicClosure κ ⊗[κ] Q)) :=
    (M).identityKernel_geometricallyConnected D m
  letI : Algebra (AlgebraicClosure κ) (Q ⊗[κ] AlgebraicClosure κ) :=
    Algebra.TensorProduct.rightAlgebra
  let swap : PrimeSpectrum (AlgebraicClosure κ ⊗[κ] Q) ≃ₜ
      PrimeSpectrum (Q ⊗[κ] AlgebraicClosure κ) :=
    PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.commRight κ (AlgebraicClosure κ) Q).toRingEquiv
  exact swap.surjective.connectedSpace swap.continuous

set_option maxHeartbeats 2400000 in
/-- Lang's theorem on the quotient cut out by the descended idempotent. -/
def twistRestrictedTorsorRationalPoint :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : GrpObj (affine (A := κ) Q) := (M).identityKernelGroup D m
  let c := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let finiteType := @twistRestrictedTorsorFiniteType A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let cover := @twistRestrictedTorsorSchemeFlatSurjective A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let pair := @twistRestrictedPairIsoOfQuadraticChart A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let pairHom := @twistRestrictedPairIsoOfQuadraticChartHom A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let actionOne := @twistRestrictedTorsorActionOne A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let actionMul := @twistRestrictedTorsorActionMul A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let act := (affineTensorIso Q _).inv ≫ affineMap (c hm hR)
    let laws := And.intro
      (actionOne hm hR (AlgebraicClosure κ))
      (actionMul hm hR (AlgebraicClosure κ))
    @Manuscript.Section07.affineLeftTorsor_nonempty_rationalPoint κ fieldκ Q _
      _ _ _ _ finiteκ inferInstance ((M).identityKernel_smooth D m hm)
      (restrictedLangKernel_canonical_connected D L t m) (finiteType hm hR)
      act laws (cover hm hR).2 (pair hm hR) (pairHom hm hR)

end LocalDensityMass.BasedLattice
