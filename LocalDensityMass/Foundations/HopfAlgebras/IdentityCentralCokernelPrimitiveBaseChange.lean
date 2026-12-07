import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelPrimitiveBaseChange
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveBaseChange
import LocalDensityMass.Geometry.Smoothening.HopfSkewPrimitiveNormalization
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraDualNumbers
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralEnvelopingCokernel

/-! Same Q has zero primitives after every scalar extension.
No extension/primitive-free/FT/duality/quotient certificate is supplied. -/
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
local instance cokernelCokernelPrimitiveBaseChangeAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance cokernelCokernelPrimitiveBaseChangeAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance cokernelCokernelPrimitiveBaseChangeAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

/-- In particular this applies to every field extension, not only algebraic ones.
The scalar receiver may also be zero or nonreduced. No extra receiver premise. -/
theorem identityCentralEnvelopingCokernel_scalar_primitives_zero :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (L.identityCentralEnvelopingCokernelAlgebra D m hm)) :=
      L.identityCentralEnvelopingCokernelGroup D m hm
    letI native : HopfAlgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      AffineHopf.hopf (k := κ) _
    letI : Algebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra
    letI : Module κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (S : Type u) [CommRing S] [Algebra κ S]
      (x : S ⊗[κ] L.identityCentralEnvelopingCokernelAlgebra D m hm),
      Bialgebra.IsPrimitiveElem S x → x=0 := by
  exact AffineCenter.centralEnvelopingCokernel_scalar_primitives_zero (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- Same scalar Hopf algebra has no normalized skew primitive. -/
theorem identityCentralEnvelopingCokernel_scalar_skew_primitives_zero :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (L.identityCentralEnvelopingCokernelAlgebra D m hm)) :=
      L.identityCentralEnvelopingCokernelGroup D m hm
    letI native : HopfAlgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      AffineHopf.hopf (k := κ) _
    letI : Algebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra
    letI : Module κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (S : Type u) [CommRing S] [Algebra κ S]
      (a b : S ⊗[κ] L.identityCentralEnvelopingCokernelAlgebra D m hm),
      Coalgebra.comul (R := S) a = a ⊗ₜ[S] a → Coalgebra.counit (R := S) a = 1 →
      Coalgebra.comul (R := S) b = a ⊗ₜ[S] b + b ⊗ₜ[S] a → b=0 := by
  exact AffineCenter.centralEnvelopingCokernel_scalar_skew_primitives_zero (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- Every finite coalgebra actually embedded after every field extension
has NO convolution-dual surjection to that field's dual numbers. -/
theorem identityCentralEnvelopingCokernel_field_no_dual_number_quotient :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (L.identityCentralEnvelopingCokernelAlgebra D m hm)) :=
      L.identityCentralEnvelopingCokernelGroup D m hm
    letI native : HopfAlgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      AffineHopf.hopf (k := κ) _
    letI : Algebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra
    letI : Module κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (K : Type u) [Field K] [Algebra κ K]
      (C : Type u) [AddCommGroup C] [Module K C] [Coalgebra K C] [Module.Finite K C]
      (j : C →ₗc[K] K ⊗[κ] L.identityCentralEnvelopingCokernelAlgebra D m hm),
      Function.Injective j →
      ∀ f : WithConv (C →ₗ[K] K) →ₐ[K] TrivSqZeroExt K K, ¬ Function.Surjective f := by
  exact AffineCenter.centralEnvelopingCokernel_field_no_dual_number_quotient (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

end LocalDensityMass.BasedLattice
