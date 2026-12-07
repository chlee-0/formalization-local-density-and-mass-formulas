import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Exact one-variable comparison of the Ga coordinate map.
No field,primitive,flatness or group property is inferred from nonzeroness here. -/
noncomputable section
namespace LocalDensityMass.PrimitiveGaCoordinateInjection
universe u
variable {k : Type u} [CommRing k] (S : Type u) [CommRing S] [Algebra k S]
  [CategoryTheory.GrpObj (AffineEtaleReduction.affine (A := k) S)] (r : S)

theorem coordinateMap_eq : AffinePrimitiveAdditiveMap.coordinateMap (k := k) S r =
    (Polynomial.aeval r).comp (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).toAlgHom := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i⟩
  cases i
  simp only [AffinePrimitiveAdditiveMap.coordinateMap,MvPolynomial.aeval_X,
    AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
  erw [MvPolynomial.uniqueAlgEquiv_apply]
  simp

theorem injective
    (h : Function.Injective (Polynomial.aeval r : Polynomial k →ₐ[k] S)) :
    Function.Injective (AffinePrimitiveAdditiveMap.coordinateMap (k := k) S r) := by
  rw [coordinateMap_eq]
  exact h.comp (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).injective
end LocalDensityMass.PrimitiveGaCoordinateInjection
