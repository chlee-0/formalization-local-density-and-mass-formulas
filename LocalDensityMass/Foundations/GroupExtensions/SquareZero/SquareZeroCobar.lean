import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-! The coefficient comodule and low-degree right cobar differentials for Conrad B.2.6.
The Lie module is the dual of `ker ε / (ker ε)²` on the special fibre.
The adjoint coaction is TauCeti's universal-point coaction, corestricted along `f₀#`.
The square-zero coefficient has the trivial coaction. -/

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {K R B J V : Type*} [CommRing K] [CommRing R] [HopfAlgebra K R]
  [CommRing B] [Bialgebra K B] [AddCommGroup J] [Module K J] [AddCommGroup V] [Module K V]

/-- The cotangent dual of the special-fibre group tensored with its ideal of definition. -/
abbrev LieCoefficient (K R J : Type*) [CommRing K] [CommRing R] [Bialgebra K R]
    [AddCommGroup J] [Module K J] :=
  Module.Dual K (TauCeti.Bialgebra.CotangentSpace K R) ⊗[K] J

/-- Pull back the adjoint action by the given group homomorphism, then tensor with
the trivial comodule on the square-zero ideal. -/
def coefficientComodule [Algebra.Smooth K R] (f₀ : R →ₐc[K] B) :
    TauCeti.Comodule K B (LieCoefficient K R J) := by
  letI lieAdjoint : TauCeti.Comodule K R (Module.Dual K
      (TauCeti.Bialgebra.CotangentSpace K R)) := Derivation.adjointComodule
  letI lieRestricted : TauCeti.Comodule K B (Module.Dual K
      (TauCeti.Bialgebra.CotangentSpace K R)) := TauCeti.Comodule.Corestrict f₀.toCoalgHom
  letI idealTrivial : TauCeti.Comodule K B J := TauCeti.Comodule.trivial
  exact TauCeti.Comodule.tensor K B (Module.Dual K (TauCeti.Bialgebra.CotangentSpace K R)) J

/-- Insert a unit at the right of a cochain. -/
def appendUnit (K B : Type*) [CommRing K] [CommRing B] [Algebra K B]
    (V : Type*) [AddCommGroup V] [Module K V] : V →ₗ[K] V ⊗[K] B :=
  (TensorProduct.mk K V B).flip 1

/-- `d⁰(v) = ρ(v) - v ⊗ 1`. -/
def cobarD0 (ρ : TauCeti.Comodule K B V) : V →ₗ[K] V ⊗[K] B :=
  ρ.coact - appendUnit K B V

/-- `d¹(v ⊗ b) = ρ(v) ⊗ b - v ⊗ Δ(b) + v ⊗ b ⊗ 1`. -/
def cobarD1 (ρ : TauCeti.Comodule K B V) : V ⊗[K] B →ₗ[K] V ⊗[K] (B ⊗[K] B) :=
  (TensorProduct.assoc K V B B).toLinearMap ∘ₗ ρ.coact.rTensor B -
    (Coalgebra.comul (R := K) (A := B)).lTensor V +
    (appendUnit K B B).lTensor V

/-- `d²(v ⊗ b ⊗ c) = ρ(v) ⊗ b ⊗ c - v ⊗ Δ(b) ⊗ c
+ v ⊗ b ⊗ Δ(c) - v ⊗ b ⊗ c ⊗ 1`. -/
def cobarD2 (ρ : TauCeti.Comodule K B V) :
    V ⊗[K] (B ⊗[K] B) →ₗ[K] V ⊗[K] (B ⊗[K] (B ⊗[K] B)) :=
  (TensorProduct.assoc K V B (B ⊗[K] B)).toLinearMap ∘ₗ ρ.coact.rTensor (B ⊗[K] B) -
    ((TensorProduct.assoc K B B B).toLinearMap ∘ₗ
      (Coalgebra.comul (R := K) (A := B)).rTensor B).lTensor V +
    ((Coalgebra.comul (R := K) (A := B)).lTensor B).lTensor V -
    ((appendUnit K B B).lTensor B).lTensor V

end
end LocalDensityMass.Foundations.ConradB35
