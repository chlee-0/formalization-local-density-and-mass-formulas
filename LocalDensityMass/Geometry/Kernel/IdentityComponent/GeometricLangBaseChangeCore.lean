import LocalDensityMass.Geometry.Kernel.IdentityComponent.FiniteFieldLangLiftingCore

/-! Algebraic-closure and scalar-tower comparisons for geometric Lang.
No new-base connectedness or tensor-coordinate certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.GeometricLangBaseChange
variable {k : Type u} [Field k]
variable (R : Type u) [CommRing R] [Algebra k R]
variable (E K : Type u) [Field E] [Field K] [Algebra k E] [Algebra E K]
  [Algebra k K] [IsScalarTower k E K]
local instance rightE : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance rightK : Algebra K ((R ⊗[k] E) ⊗[E] K) := Algebra.TensorProduct.rightAlgebra

/-- The double right tensor ring is the same left scalar ring. -/
def towerRingEquiv : (R ⊗[k] E) ⊗[E] K ≃+* K ⊗[k] R :=
  (Algebra.TensorProduct.commRight E K (R ⊗[k] E)).symm.toRingEquiv.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
      (Algebra.TensorProduct.commRight k E R).symm).toRingEquiv.trans
        (Algebra.TensorProduct.cancelBaseChange k E K K R).toRingEquiv)

omit [Field E] [Algebra k E] [Algebra E K] [IsScalarTower k E K] in
/-- Algebraic closed receiving fields have the closure topology. -/
theorem closed_field_connected [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    [ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] R))] :
    ConnectedSpace (PrimeSpectrum (K ⊗[k] R)) := by
  letI : IsAlgClosure k K := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv k (AlgebraicClosure k) K
  let c := Algebra.TensorProduct.congr e (AlgEquiv.refl : R ≃ₐ[k] R)
  let h := PrimeSpectrum.homeomorphOfRingEquiv c.toRingEquiv
  exact h.surjective.connectedSpace h.continuous

/-- Finite-base scalar extension has connected closure fibre, from
 the closure and whole-ring tensor-tower comparison. -/
theorem finite_base_connected [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    [ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] R))] :
    ConnectedSpace (PrimeSpectrum ((R ⊗[k] E) ⊗[E] K)) := by
  letI := closed_field_connected (k := k) R K
  let h : PrimeSpectrum (K ⊗[k] R) ≃ₜ PrimeSpectrum ((R ⊗[k] E) ⊗[E] K) :=
    PrimeSpectrum.homeomorphOfRingEquiv (towerRingEquiv (k := k) R E K).symm
  exact h.surjective.connectedSpace h.continuous

end LocalDensityMass.GeometricLangBaseChange
