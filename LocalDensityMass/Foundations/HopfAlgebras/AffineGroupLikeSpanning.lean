import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraGroupLike
import LocalDensityMass.Foundations.FiniteGroups.FiniteArtinianSplitDual
import LocalDensityMass.Foundations.FiniteGroups.FiniteArtinianLocalFactors
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralCokernelExtendedCuts
import LocalDensityMass.Foundations.FlatDescent.TensorFiniteCoefficientFamily
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraScalarCuts
import LocalDensityMass.Foundations.HopfAlgebras.AffineCocommutativeCoalgebra
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralCokernelPrimitiveBaseChange
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralCokernelDualNumbers

/-! An affine comparison isolates finite-cut construction from manuscript type reduction. The finite-embedding obstruction is explicit here
and internally discharged by the source application. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineGroupLikeSpanning
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]

/-- Finite-cut product coordinates span every scalar coordinate. -/
theorem span (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (hcomm : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
      (p q : X ⟶ AffineEtaleReduction.affine (A := k) R), p*q = q*p) :
    letI native : HopfAlgebra k R := AffineHopf.hopf (k := k) R
    letI : Module k R := native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra k R := native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    (∀ (C : Type u) [AddCommGroup C] [Module K C] [Coalgebra K C] [Module.Finite K C]
      (j : C →ₗc[K] K ⊗[k] R), Function.Injective j →
      ∀ f : WithConv (C →ₗ[K] K) →ₐ[K] TrivSqZeroExt K K, ¬ Function.Surjective f) →
      Submodule.span K {x : K ⊗[k] R | IsGroupLikeElem K x} = ⊤ := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := k) R) := inferInstance
  letI native : HopfAlgebra k R := AffineHopf.hopf (k := k) R
  letI : Module k R := native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra k R := native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro hObstruction
  apply top_unique
  intro x hx
  let s : Finset (K ⊗[k] R) := {x}
  let B : Type u := R
  letI : GrpObj (AffineEtaleReduction.affine (A := k) B) := target
  letI : Module k B := native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra k B := native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  let t : Finset B := TensorFiniteCoefficientFamily.coefficients (k := k) (M := K) (N := B) s
  let V : Submodule k B := AffineFiniteCoalgebra.space (k := k) B t
  letI c : Coalgebra k V := AffineFiniteCoalgebra.coalgebra (k := k) B t
  letI hfin : Module.Finite k V := AffineFiniteCoalgebra.finite (k := k) B t
  let i : V →ₗc[k] B := AffineFiniteCoalgebra.inclusion (k := k) B t
  have hi : Function.Injective i := AffineFiniteCoalgebra.inclusion_injective (k := k) B t
  letI hcocomm : Coalgebra.IsCocomm k V := AffineCocommutativeCoalgebra.cut B hcomm t
  letI hfinK : Module.Finite K (K ⊗[k] V) := FiniteCoalgebraScalarCuts.finite (C := V) K
  let j : K ⊗[k] V →ₗc[K] K ⊗[k] B :=
    FiniteCoalgebraScalarCuts.inclusion (k := k) (C := V) (R := B) K i
  have hj : Function.Injective j := FiniteCoalgebraScalarCuts.inclusion_injective (k := k) (C := V) (R := B) K i hi
  have hcontains : ∀ x ∈ s, ∃ y, j y = x := by
    intro x hx
    obtain ⟨y,hy⟩ := TensorFiniteCoefficientFamily.coefficients_spec (k := k) (M := K) (N := B) s V
      (AffineFiniteCoalgebra.mem_space_of_mem_seed (k := k) B t) x hx
    refine ⟨y,?_⟩
    exact (FiniteCoalgebraScalarCuts.inclusion_apply (k := k) (C := V) (R := B) K i y).trans hy
  have hV : Module.Finite k V := hfin
  have hco : Coalgebra.IsCocomm K (K ⊗[k] V) := inferInstance
  have hscalar : ∀ a v, j (a ⊗ₜ[k] v) = a ⊗ₜ[k] v.val := fun _ _ => rfl
  letI : Module.Finite K (WithConv (K ⊗[k] V →ₗ[K] K)) :=
    FiniteCoalgebraDual.finite (K := K) (K ⊗[k] V)
  have hno : ∀ f : WithConv (K ⊗[k] V →ₗ[K] K) →ₐ[K] TrivSqZeroExt K K,
      ¬ Function.Surjective f := hObstruction (K ⊗[k] V) j hj
  have hlocal : FiniteArtinianLocalFields.localFields
      (K := K) (R := WithConv (K ⊗[k] V →ₗ[K] K)) :=
    FiniteArtinianLocalFields.of_localFactors
      (FiniteArtinianLocalFactors.localFactors_proved
        (K := K) (R := WithConv (K ⊗[k] V →ₗ[K] K)) hno)
  let e : WithConv (K ⊗[k] V →ₗ[K] K) ≃ₐ[K]
      (MaximalSpectrum (WithConv (K ⊗[k] V →ₗ[K] K)) → K) :=
    FiniteArtinianSplitDual.productEquiv hlocal
  obtain ⟨y,hy⟩ := hcontains x (by simp [s])
  rw [← hy]
  exact FiniteCoalgebraGroupLike.image_mem_groupLike_span (k := K) (K ⊗[k] V) e j y

end LocalDensityMass.AffineGroupLikeSpanning
