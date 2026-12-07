import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusSkewAlgebraAction
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation

/-! A skew basis constructs polynomial/enveloping maps and
both entire inverse equations. No algebra independence/equivalence certificate. -/
noncomputable section
namespace LocalDensityMass.PrimitiveSkewPolynomialEquiv
open PrimitiveFrobeniusCoordinates FrobeniusEnvelopingAlgebra
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule TensorProduct
universe u
variable {k R : Type u} {I : Type} [Field k] [CharP k 2] [CommRing R] [HopfAlgebra k R]
  (b : Module.Basis I (SkewPolynomial k) (Carrier k R))
variable {T : Type u} [CommRing T] [Algebra k T]
local instance action : Module (SkewPolynomial k) T := FrobeniusSkewAlgebraAction.algebraModule k T

/-- Basis extension into the squaring action. -/
def values (v : I → T) : Carrier k R →ₗ[k] T where
  toFun := b.constr ℕ v
  map_add' := (b.constr ℕ v).map_add
  map_smul' c m := by
    rw [← PrimitiveFrobeniusSkewModule.constant_smul k R]
    exact ((b.constr ℕ v).map_smul (SkewPolynomial.C c) m).trans
      (FrobeniusSkewAlgebraAction.constant_smul k T c _)

theorem values_basis (v : I → T) (i : I) : values b v (b i)=v i :=
  b.constr_basis ℕ v i

theorem values_frobenius (v : I → T) (m : Carrier k R) :
    values b v (frobenius k R m)=values b v m^2 := by
  rw [← PrimitiveFrobeniusSkewModule.variable_smul k R]
  exact ((b.constr ℕ v).map_smul SkewPolynomial.X m).trans
    (FrobeniusSkewAlgebraAction.variable_smul k T _)

/-- Compatible maps agree on every primitive when they agree on skew basis. -/
theorem compatible_ext (f g : Carrier k R →ₗ[k] T)
    (hf : ∀ m, f (frobenius k R m)=f m^2)
    (hg : ∀ m, g (frobenius k R m)=g m^2)
    (h : ∀ i, f (b i)=g (b i)) : f=g := by
  have he : FrobeniusSkewAlgebraAction.compatible f hf =
      FrobeniusSkewAlgebraAction.compatible g hg := b.ext h
  exact LinearMap.ext (fun m => LinearMap.congr_fun he m)

abbrev U := PrimitiveEnvelopingEvaluation.CoordinateAlgebra k R

def toPolynomial : U (k := k) (R := R) →ₐ[k] MvPolynomial I k :=
  lift (frobenius k R) (values b MvPolynomial.X) (values_frobenius b MvPolynomial.X)

def fromPolynomial : MvPolynomial I k →ₐ[k] U (k := k) (R := R) :=
  MvPolynomial.aeval (fun i => generator k (Carrier k R) (frobenius k R) (b i))

theorem toPolynomial_generator (m : Carrier k R) :
    toPolynomial b (generator k _ (frobenius k R) m)=values b MvPolynomial.X m :=
  lift_generator _ _ _ m

theorem fromPolynomial_X (i : I) :
    fromPolynomial b (MvPolynomial.X i)=generator k _ (frobenius k R) (b i) :=
  MvPolynomial.aeval_X _ i

theorem polynomial_inverse : (toPolynomial b).comp (fromPolynomial b)=AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,fromPolynomial_X,toPolynomial_generator,values_basis,AlgHom.id_apply]

theorem enveloping_inverse : (fromPolynomial b).comp (toPolynomial b)=AlgHom.id k _ := by
  apply hom_ext (frobenius k R)
  intro m
  have he : (fromPolynomial b).toLinearMap.comp (values b MvPolynomial.X) =
      generator k (Carrier k R) (frobenius k R) := by
    apply compatible_ext b
    · intro x
      simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,values_frobenius,map_pow]
    · exact generator_frobenius k _ _
    · intro i
      simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,values_basis,fromPolynomial_X]
  simp only [AlgHom.comp_apply,toPolynomial_generator,AlgHom.id_apply]
  exact (congrArg (fun f : Carrier k R →ₗ[k] U (k := k) (R := R) => f m) he)

def algebraEquiv : U (k := k) (R := R) ≃ₐ[k] MvPolynomial I k :=
  AlgEquiv.ofAlgHom (toPolynomial b) (fromPolynomial b)
    (polynomial_inverse b) (enveloping_inverse b)

theorem algebraEquiv_symm_X (i : I) :
    (algebraEquiv b).symm (MvPolynomial.X i)=generator k _ (frobenius k R) (b i) :=
  fromPolynomial_X b i

/-- Literal additive polynomial coproduct,including the empty variable set. -/
def polynomialDelta : MvPolynomial I k →ₐ[k] MvPolynomial I k ⊗[k] MvPolynomial I k :=
  MvPolynomial.aeval (fun i => 1 ⊗ₜ[k] MvPolynomial.X i + MvPolynomial.X i ⊗ₜ[k] 1)

def polynomialEpsilon : MvPolynomial I k →ₐ[k] k := MvPolynomial.aeval (fun _ => 0)

/-- Entire coproduct triangle of the constructed inverse equivalence. -/
theorem fromPolynomial_delta :
    (FrobeniusEnvelopingGroup.delta k (Carrier k R) (frobenius k R)).comp (fromPolynomial b) =
      (Algebra.TensorProduct.map (fromPolynomial b) (fromPolynomial b)).comp
        (polynomialDelta (I := I) (k := k)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,fromPolynomial_X,FrobeniusEnvelopingGroup.delta_generator,
    polynomialDelta,MvPolynomial.aeval_X,map_add,Algebra.TensorProduct.map_tmul,map_one]

/-- Entire counit triangle of the same constructed inverse. -/
theorem fromPolynomial_epsilon :
    (FrobeniusEnvelopingGroup.epsilon k (Carrier k R) (frobenius k R)).comp (fromPolynomial b) =
      polynomialEpsilon (I := I) (k := k) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,fromPolynomial_X,FrobeniusEnvelopingGroup.epsilon_generator,
    polynomialEpsilon,MvPolynomial.aeval_X]

end LocalDensityMass.PrimitiveSkewPolynomialEquiv
