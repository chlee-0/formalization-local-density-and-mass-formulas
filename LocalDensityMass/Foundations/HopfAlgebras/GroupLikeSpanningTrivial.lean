import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Coalgebra.GroupLike

/-! Group-like spanning plus group-like triviality gives whole scalar
coordinate generation. The same scalar map is recovered by linear descent. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.GroupLikeSpanningTrivial
universe u

/-- Whole group-like span forces entire scalar-map surjectivity when each is1. -/
theorem scalar_surjective {K R : Type u} [Field K] [CommRing R] [Bialgebra K R]
    (hspan : Submodule.span K {x : R | IsGroupLikeElem K x} = ⊤)
    (hone : ∀ x : R, IsGroupLikeElem K x → x = 1) :
    Function.Surjective (algebraMap K R) := by
  intro x
  have hle : Submodule.span K {x : R | IsGroupLikeElem K x} ≤
      LinearMap.range (Algebra.linearMap K R) := by
    apply Submodule.span_le.mpr
    intro a ha
    rw [hone a ha]
    exact ⟨1,by change algebraMap K R 1 = 1; exact map_one (algebraMap K R)⟩
  have hx : x ∈ Submodule.span K {x : R | IsGroupLikeElem K x} := by rw [hspan]; trivial
  exact hle hx

/-- Scalar generation descends by an functional taking1 at the scalar unit. -/
theorem scalar_surjective_descends {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (K : Type u) [Field K] [Algebra k K]
    (h : Function.Surjective (algebraMap K (K ⊗[k] R))) :
    Function.Surjective (algebraMap k R) := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  intro r
  obtain ⟨a,ha⟩ := h ((1 : K) ⊗ₜ[k] r)
  have he := congrArg (PrimitiveBaseChange.slice K φ) ha
  change PrimitiveBaseChange.slice K φ (a ⊗ₜ[k] (1 : R)) =
    PrimitiveBaseChange.slice K φ ((1 : K) ⊗ₜ[k] r) at he
  rw [PrimitiveBaseChange.slice_tmul,PrimitiveBaseChange.slice_tmul,hφ,one_smul] at he
  exact ⟨φ a,by simpa only [Algebra.smul_def,mul_one] using he⟩

/-- The counit makes the same scalar algebra map injective. -/
theorem scalar_injective {k R : Type u} [Field k] [CommRing R] [Bialgebra k R] :
    Function.Injective (algebraMap k R) := by
  intro a b h
  have he := congrArg (Bialgebra.counitAlgHom k R) h
  simpa only [AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply] using he

/-- An algebra equivalence with the coefficient field, not a triviality certificate. -/
def equivScalar {k R : Type u} [Field k] [CommRing R] [Bialgebra k R]
    (h : Function.Surjective (algebraMap k R)) : R ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k R) ⟨scalar_injective,h⟩).symm

end LocalDensityMass.GroupLikeSpanningTrivial
