import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelExtendedCuts
import LocalDensityMass.Foundations.FlatDescent.TensorFiniteCoefficientFamily
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraScalarCuts
import LocalDensityMass.Foundations.HopfAlgebras.AffineCocommutativeCoalgebra
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralCokernelPrimitiveBaseChange
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralCokernelDualNumbers

/-! Every scalar finite coefficient family supplies finite coalgebra embedding and its finite Artinian commutative convolution dual. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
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
local instance trivialityCokernelExtendedCutsAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance trivialityCokernelExtendedCutsAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance trivialityCokernelExtendedCutsAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

/-- Finite cuts after every field extension, with Artinian duals.
Only K and the finite tensor family are supplied. No cut certificate. -/
theorem identityCentralEnvelopingCokernel_extended_finite_cuts :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (L.identityCentralEnvelopingCokernelAlgebra D m hm)) :=
      L.identityCentralEnvelopingCokernelGroup D m hm
    letI native : HopfAlgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (K : Type u) [Field K] [Algebra κ K]
      (s : Finset (K ⊗[κ] L.identityCentralEnvelopingCokernelAlgebra D m hm)),
      ∃ V : Submodule κ (L.identityCentralEnvelopingCokernelAlgebra D m hm),
        Module.Finite κ V ∧ ∃ c : Coalgebra κ V, letI := c
          Module.Finite K (K ⊗[κ] V) ∧
          ∃ j : K ⊗[κ] V →ₗc[K] K ⊗[κ] L.identityCentralEnvelopingCokernelAlgebra D m hm,
            Function.Injective j ∧ (∀ a v, j (a ⊗ₜ[κ] v) = a ⊗ₜ[κ] v.val) ∧
            (∀ x ∈ s, ∃ y, j y = x) ∧
            Coalgebra.IsCocomm K (K ⊗[κ] V) ∧
            Module.Finite K (WithConv (K ⊗[κ] V →ₗ[K] K)) ∧
            IsArtinianRing (WithConv (K ⊗[κ] V →ₗ[K] K)) ∧
            (∀ f g : WithConv (K ⊗[κ] V →ₗ[K] K), f*g = g*f) ∧
            ∀ f : WithConv (K ⊗[κ] V →ₗ[K] K) →ₐ[K] TrivSqZeroExt K K,
              ¬ Function.Surjective f := by
  exact AffineCenter.centralEnvelopingCokernel_extended_finite_cuts (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

end LocalDensityMass.BasedLattice
