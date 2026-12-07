import LocalDensityMass.Foundations.FlatDescent.TensorFiniteCoefficientFamily
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraScalarCuts
import LocalDensityMass.Foundations.HopfAlgebras.AffineCocommutativeCoalgebra
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelPrimitiveBaseChange
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelDualNumbers

/-! Every scalar finite coefficient family supplies finite coalgebra embedding and its finite Artinian commutative convolution dual. -/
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
/-- Finite cuts after every field extension, with Artinian duals.
Only K and the finite tensor family are supplied. No cut certificate. -/
theorem centralEnvelopingCokernel_extended_finite_cuts :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (K : Type u) [Field K] [Algebra κ K]
      (s : Finset (K ⊗[κ] centralEnvelopingCokernelAlgebra G)),
      ∃ V : Submodule κ (centralEnvelopingCokernelAlgebra G),
        Module.Finite κ V ∧ ∃ c : Coalgebra κ V, letI := c
          Module.Finite K (K ⊗[κ] V) ∧
          ∃ j : K ⊗[κ] V →ₗc[K] K ⊗[κ] centralEnvelopingCokernelAlgebra G,
            Function.Injective j ∧ (∀ a v, j (a ⊗ₜ[κ] v) = a ⊗ₜ[κ] v.val) ∧
            (∀ x ∈ s, ∃ y, j y = x) ∧
            Coalgebra.IsCocomm K (K ⊗[κ] V) ∧
            Module.Finite K (WithConv (K ⊗[κ] V →ₗ[K] K)) ∧
            IsArtinianRing (WithConv (K ⊗[κ] V →ₗ[K] K)) ∧
            (∀ f g : WithConv (K ⊗[κ] V →ₗ[K] K), f*g = g*f) ∧
            ∀ f : WithConv (K ⊗[κ] V →ₗ[K] K) →ₐ[K] TrivSqZeroExt K K,
              ¬ Function.Surjective f := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro K _ _ s
  let B : Type u := centralEnvelopingCokernelAlgebra G
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) B) := target
  letI : Module κ B := native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ B := native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  let t : Finset B := TensorFiniteCoefficientFamily.coefficients (k := κ) (M := K) (N := B) s
  let V : Submodule κ B := AffineFiniteCoalgebra.space (k := κ) B t
  letI c : Coalgebra κ V := AffineFiniteCoalgebra.coalgebra (k := κ) B t
  letI hfin : Module.Finite κ V := AffineFiniteCoalgebra.finite (k := κ) B t
  let i : V →ₗc[κ] B := AffineFiniteCoalgebra.inclusion (k := κ) B t
  have hi : Function.Injective i := AffineFiniteCoalgebra.inclusion_injective (k := κ) B t
  have hcomm : ∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
      (p q : X ⟶ AffineEtaleReduction.affine (A := κ) B), p*q = q*p :=
    centralEnvelopingCokernel_point_comm G hG
  letI hcocomm : Coalgebra.IsCocomm κ V := AffineCocommutativeCoalgebra.cut B hcomm t
  letI hfinK : Module.Finite K (K ⊗[κ] V) := FiniteCoalgebraScalarCuts.finite (C := V) K
  let j : K ⊗[κ] V →ₗc[K] K ⊗[κ] B :=
    FiniteCoalgebraScalarCuts.inclusion (k := κ) (C := V) (R := B) K i
  have hj : Function.Injective j := FiniteCoalgebraScalarCuts.inclusion_injective (k := κ) (C := V) (R := B) K i hi
  have hcontains : ∀ x ∈ s, ∃ y, j y = x := by
    intro x hx
    obtain ⟨y,hy⟩ := TensorFiniteCoefficientFamily.coefficients_spec (k := κ) (M := K) (N := B) s V
      (AffineFiniteCoalgebra.mem_space_of_mem_seed (k := κ) B t) x hx
    refine ⟨y,?_⟩
    exact (FiniteCoalgebraScalarCuts.inclusion_apply (k := κ) (C := V) (R := B) K i y).trans hy
  refine ⟨V,hfin,c,hfinK,j,hj,fun _ _ => rfl,hcontains,inferInstance,
    FiniteCoalgebraDual.finite (K := K) (K ⊗[κ] V),
    FiniteCoalgebraDual.artinian (K := K) (K ⊗[κ] V),?_,?_⟩
  · intro f g
    exact mul_comm f g
  · intro f
    exact centralEnvelopingCokernel_field_no_dual_number_quotient G hG K (K ⊗[κ] V) j hj f

end LocalDensityMass.AffineCenter
