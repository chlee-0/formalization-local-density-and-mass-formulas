import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
import Mathlib.RingTheory.Flat.Basic

/-! # Normality of a Hopf ideal descends along field extensions

Ascent is `CommHopfAlgCat.isNormal_baseChangeHopfIdeal` in TauCeti. For a field
extension `K/k`, any commutative Hopf algebra `H` over `k` and any Hopf ideal `J` (whole ideal,
no finiteness, reducedness or characteristic premise), if the base-changed Hopf ideal `J_K` is
normal then `J` is normal (`isNormal_of_isNormal_baseChangeHopfIdeal`).

Proof through points (TauCeti `isNormal_iff_quotientPointsSubgroup_normal`): for a `k`-algebra
`A`, the subgroup cut out by `J` in `G(K ⊗[k] A)` is normal by
`mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem` and the normality of `J_K`; the
points map `G(A) → G(K ⊗[k] A)` along the injective `includeRight` reflects membership. -/

open CategoryTheory TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.NormalDescent

universe u

noncomputable section

/-- Normality of a Hopf ideal descends along any field extension. -/
theorem isNormal_of_isNormal_baseChangeHopfIdeal {k K : Type u} [Field k] [Field K]
    [Algebra k K] {H : _root_.CommHopfAlgCat.{u} k} {J : HopfIdeal k H}
    (hJ : (TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).IsNormal) :
    J.IsNormal := by
  classical
  rw [TauCeti.CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
  intro A
  -- normality over the `K`-algebra `K ⊗[k] A`, viewed as a `k`-algebra
  have hR : (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H J
      (CommAlgCat.of k (K ⊗[k] (A : Type u)))).Normal := by
    have hN := TauCeti.CommHopfAlgCat.quotientPointsSubgroup_normal _ _ hJ
      (CommAlgCat.of K (K ⊗[k] (A : Type u)))
    have key := fun x =>
      TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
        (K := K) (R := K ⊗[k] (A : Type u)) J x
    refine ⟨fun n hn g => (key _).mpr ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hN.conj_mem _ ((key n).mp hn) _
  -- the injective points map along `includeRight : A → K ⊗[k] A`, as a monoid hom on the
  -- Point sets of the source and target Hopf algebras
  have hι : Function.Injective
      (Algebra.TensorProduct.includeRight : (A : Type u) →ₐ[k] K ⊗[k] (A : Type u)) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  let ψ : HopfAlgebra.points (R := k) (H := (H : Type u)) A →*
      HopfAlgebra.points (R := k) (H := (H : Type u)) (CommAlgCat.of k (K ⊗[k] (A : Type u))) :=
    AlgHom.mapValue (H := (H : Type u))
      (Algebra.TensorProduct.includeRight : (A : Type u) →ₐ[k] K ⊗[k] (A : Type u))
  have hψ : ∀ (g : HopfAlgebra.points (R := k) (H := (H : Type u)) A) (h : (H : Type u)),
      (ψ g).ofConv h =
        (Algebra.TensorProduct.includeRight : (A : Type u) →ₐ[k] K ⊗[k] (A : Type u))
          (g.ofConv h) := fun g h => by
    change (AlgHom.mapValue (H := (H : Type u))
      (Algebra.TensorProduct.includeRight : (A : Type u) →ₐ[k] K ⊗[k] (A : Type u)) g).ofConv h = _
    rw [AlgHom.mapValue_apply]
    rfl
  have hmem : ∀ g : HopfAlgebra.points (R := k) (H := (H : Type u)) A,
      g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H J A ↔
        ψ g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H J
          (CommAlgCat.of k (K ⊗[k] (A : Type u))) := by
    intro g
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
      TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    refine forall₂_congr fun h _ => ?_
    rw [hψ]
    constructor
    · intro e
      rw [e, map_zero]
    · intro e
      exact hι (e.trans (map_zero _).symm)
  refine ⟨fun n hn g => ?_⟩
  rw [hmem] at hn ⊢
  rw [map_mul, map_mul, map_inv]
  exact hR.conj_mem _ hn _

end

end LocalDensityMass.Foundations.ReductiveGroups.NormalDescent
