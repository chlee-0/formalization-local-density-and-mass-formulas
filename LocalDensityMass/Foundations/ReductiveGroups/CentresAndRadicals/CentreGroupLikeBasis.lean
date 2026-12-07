import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Module.Torsion.Field

/-! # A group-like basis of the whole centre when `Z(G) ⊆ T`

Let `k` be a field, `H` a commutative Hopf algebra over `k`, `X` a commutative group and
`π : H →ₐc[k] k[X]` a surjective bialgebra map (a closed diagonalizable subgroup `D(X) ⊆ G`).
Assume the explicit containment `Z(G) ⊆ D(X)`, i.e. `kerOfSurjective π ≤ centerDefiningIdeal H`.
Then the whole centre coordinate Hopf algebra `Z = H ⧸ centerDefiningIdeal H` is spanned by its
group-like elements, and they form a `k`-basis. No algebraic closedness, reductivity, maximal
torus, smoothness or reducedness is assumed; `X` is arbitrary and nilpotents (e.g. `μ₂` in
characteristic two) are kept.

Proof: the map `k[X] ≃ H ⧸ ker π → H ⧸ Z` is a surjective bialgebra map (TauCeti
`kerLiftBialgEquiv`, `Bialgebra.Quotient.liftBialgHom`), group-like spanning passes along
surjective bialgebra maps (`CoalgHom.groupLikeSetSpan_eq_top_of_surjective`), and over a
field the spanning group-likes form a basis (`TauCeti.Subcoalgebra.groupLikeBasis`).
-/

open TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

variable {k : Type u} [Field k] (H : _root_.CommHopfAlgCat.{u} k) {X : Type u} [CommGroup X]
  (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

/-- The quotient map `H ⧸ ker π → H ⧸ Z(G)`, available when `Z(G) ⊆ D(X)`. -/
noncomputable def kernelToCentre
    (hZT : HopfIdeal.kerOfSurjective π hπ ≤ TauCeti.CommHopfAlgCat.centerDefiningIdeal H) :
    H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal →ₐc[k]
      H ⧸ (TauCeti.CommHopfAlgCat.centerDefiningIdeal H).toIdeal :=
  Bialgebra.Quotient.liftBialgHom (HopfIdeal.kerOfSurjective π hπ).toIdeal
    (Bialgebra.Quotient.mkBialgHom (TauCeti.CommHopfAlgCat.centerDefiningIdeal H).toIdeal)
    (fun x hx => by
      rw [RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (HopfIdeal.mem_toIdeal.mpr (hZT (HopfIdeal.mem_toIdeal.mp hx))))

theorem kernelToCentre_surjective
    (hZT : HopfIdeal.kerOfSurjective π hπ ≤ TauCeti.CommHopfAlgCat.centerDefiningIdeal H) :
    Function.Surjective (kernelToCentre H π hπ hZT) := by
  intro z
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk _ h,
    Bialgebra.Quotient.liftBialgHom_mk (HopfIdeal.kerOfSurjective π hπ).toIdeal _ _ h⟩

/-- If `Z(G) ⊆ D(X)`, the group-like elements span the whole centre
coordinate Hopf algebra. -/
theorem groupLikeSetSpan_centerCoordinate_eq_top
    (hZT : HopfIdeal.kerOfSurjective π hπ ≤ TauCeti.CommHopfAlgCat.centerDefiningIdeal H) :
    Subcoalgebra.groupLikeSetSpan (R := k)
      (C := TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H) Set.univ = ⊤ := by
  have hX := TauCeti.MonoidAlgebra.groupLikeSetSpan_eq_top k X
  have hK : Subcoalgebra.groupLikeSetSpan (R := k)
      (C := H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal) Set.univ = ⊤ :=
    CoalgHom.groupLikeSetSpan_eq_top_of_surjective
      (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom.toCoalgHom
      (HopfIdeal.kerLiftBialgEquiv π hπ).symm.surjective hX
  exact CoalgHom.groupLikeSetSpan_eq_top_of_surjective
    (kernelToCentre H π hπ hZT).toCoalgHom (kernelToCentre_surjective H π hπ hZT) hK

/-- The group-like elements of the whole centre coordinate Hopf algebra form a
`k`-basis, indexed by themselves. -/
noncomputable def centreGroupLikeBasis
    (hZT : HopfIdeal.kerOfSurjective π hπ ≤ TauCeti.CommHopfAlgCat.centerDefiningIdeal H) :
    Module.Basis (_root_.GroupLike k (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H)) k
      (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H) :=
  Subcoalgebra.groupLikeBasis (groupLikeSetSpan_centerCoordinate_eq_top H π hπ hZT)

@[simp] theorem centreGroupLikeBasis_apply
    (hZT : HopfIdeal.kerOfSurjective π hπ ≤ TauCeti.CommHopfAlgCat.centerDefiningIdeal H)
    (g : _root_.GroupLike k (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H)) :
    centreGroupLikeBasis H π hπ hZT g = g.val :=
  Subcoalgebra.groupLikeBasis_apply _ g

end LocalDensityMass.Foundations.ReductiveGroups
