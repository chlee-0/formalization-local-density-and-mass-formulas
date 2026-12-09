import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic

/-! Reducedness and entire coordinate-kernel detection, independent of
unneeded target smoothness declarations retained in the formulation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct MonoidalCategory
universe u
namespace LocalDensityMass.AffineReducedField
variable {k : Type u} [Field k]

variable [Fintype k]
/-- Every field change of the affine reduced finite-field scheme is reduced. -/
theorem field_reduced (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [IsReduced E.left] (K : Type u) [Field K] [Algebra k K] :
    IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E).left := by
  let R := NaiveOrthogonal.globalRing E
  letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : _root_.IsReduced R := inferInstance
  letI : _root_.IsReduced (R ⊗[k] K) := FiniteFieldReducedTensor.reduced k R K
  let e := AffineFieldFlat.fieldIso K E
  letI : IsReduced ((Over.forget _).obj (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (R ⊗[k] K))))
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso e).hom

end LocalDensityMass.AffineReducedField

namespace LocalDensityMass.PrimeSurjectiveReduced
variable {R S : Type*} [CommRing R] [CommRing S] [IsReduced R]
/-- Prime-surjectivity detects the entire coordinate kernel in a reduced target. -/
theorem injective (φ : R →+* S) (h : Function.Surjective (PrimeSpectrum.comap φ)) : Function.Injective φ := by
  intro a b hab
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply nilpotent_iff_mem_prime.mpr
  intro I hI
  obtain ⟨P,hP⟩ := h ⟨I,hI⟩
  have hp : a-b ∈ Ideal.comap φ P.asIdeal := by
    change φ (a-b) ∈ P.asIdeal
    rw [map_sub,hab,sub_self]
    exact Ideal.zero_mem _
  have he : Ideal.comap φ P.asIdeal = I := congrArg PrimeSpectrum.asIdeal hP
  rw [← he]
  exact hp
end LocalDensityMass.PrimeSurjectiveReduced
