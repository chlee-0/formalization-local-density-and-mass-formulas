import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveBaseChange
import LocalDensityMass.Geometry.Smoothening.HopfSkewPrimitiveNormalization
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraDualNumbers
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingCokernel

/-! Same constructed Q has zero primitives after every scalar extension.
No extension/primitive-free/FT/duality/quotient certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)

include hG in
/-- In particular this applies to every field extension, not only algebraic ones.
The scalar receiver may also be zero or nonreduced. No extra receiver premise. -/
theorem centralEnvelopingCokernel_scalar_primitives_zero :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Algebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (S : Type u) [CommRing S] [Algebra κ S]
      (x : S ⊗[κ] centralEnvelopingCokernelAlgebra G),
      Bialgebra.IsPrimitiveElem S x → x=0 := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Algebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro S _ _ x hx
  apply PrimitiveBaseChange.eq_zero _ S ?_ x hx
  intro r hr
  exact congrArg Subtype.val (centralEnvelopingCokernel_primitives_zero G hG ⟨r,hr⟩)

include hG in
/-- Same scalar Hopf algebra has no normalized skew primitive. -/
theorem centralEnvelopingCokernel_scalar_skew_primitives_zero :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Algebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (S : Type u) [CommRing S] [Algebra κ S]
      (a b : S ⊗[κ] centralEnvelopingCokernelAlgebra G),
      Coalgebra.comul (R := S) a = a ⊗ₜ[S] a → Coalgebra.counit (R := S) a = 1 →
      Coalgebra.comul (R := S) b = a ⊗ₜ[S] b + b ⊗ₜ[S] a → b=0 := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Algebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro S _ _ a b ha hε hb
  exact HopfSkewPrimitiveNormalization.eq_zero
    (centralEnvelopingCokernel_scalar_primitives_zero G hG S) a b ha hε hb

include hG in
/-- Every finite coalgebra actually embedded after every field extension
has NO convolution-dual surjection to that field's dual numbers. -/
theorem centralEnvelopingCokernel_field_no_dual_number_quotient :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Algebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (K : Type u) [Field K] [Algebra κ K]
      (C : Type u) [AddCommGroup C] [Module K C] [Coalgebra K C] [Module.Finite K C]
      (j : C →ₗc[K] K ⊗[κ] centralEnvelopingCokernelAlgebra G),
      Function.Injective j →
      ∀ f : WithConv (C →ₗ[K] K) →ₐ[K] TrivSqZeroExt K K, ¬ Function.Surjective f := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Algebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro K _ _ C _ _ _ _ j hj f
  apply FiniteCoalgebraDualNumbers.not_surjective_of_skew_zero C f j hj
  exact centralEnvelopingCokernel_scalar_skew_primitives_zero G hG K

end LocalDensityMass.AffineCenter
