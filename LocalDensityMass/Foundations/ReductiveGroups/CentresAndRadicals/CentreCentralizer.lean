import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.Basic

/-! # The centre lies in the centralizer of a diagonalizable subgroup

For a field `k`, a commutative Hopf algebra `H` over `k`, a commutative group `X` and any
bialgebra map `π : H →ₐc[k] k[X]` (a homomorphism `D(X) → G`), the whole scheme-theoretic centre
`Z(G)` is contained in the whole centralizer `C_G(D(X))`. Contravariantly, the centralizer Hopf
ideal is contained in the centre Hopf ideal. No reductivity, maximality, smoothness,
reducedness, algebraic closedness or surjectivity is assumed; nilpotents and characteristic two
are kept.

Proof: the universal point of the centre quotient is a central point
(`mem_centerPointsSubgroup_iff`), so it commutes with every point of `D(X)` over every
extension algebra; by `centralizerHopfIdeal_le_ker_iff` it kills the centralizer ideal.
-/

open WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

/-- **`Z(G) ⊆ C_G(D(X))`** as whole closed subgroup schemes. -/
theorem centralizerHopfIdeal_le_centerDefiningIdeal {k : Type u} [Field k]
    (H : _root_.CommHopfAlgCat.{u} k) {X : Type u} [CommGroup X]
    (π : H →ₐc[k] MonoidAlgebra k X) :
    BialgHom.centralizerHopfIdeal π ≤ TauCeti.CommHopfAlgCat.centerDefiningIdeal H := by
  let I := TauCeti.CommHopfAlgCat.centerDefiningIdeal H
  let A : CommAlgCat.{u} k := CommAlgCat.of k (H ⧸ I.toIdeal)
  let q : WithConv (H →ₐ[k] A) := toConv (Ideal.Quotient.mkₐ k I.toIdeal)
  have hqmem : q ∈ TauCeti.CommHopfAlgCat.centerPointsSubgroup H A := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mpr hx)
  have hcentral := (TauCeti.CommHopfAlgCat.mem_centerPointsSubgroup_iff H A q).mp hqmem
  have hle : (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker q.ofConv := by
    rw [BialgHom.centralizerHopfIdeal_le_ker_iff π q]
    intro B _ _ φ t
    exact (TauCeti.HopfAlgebra.isCentralPoint_def q).mp hcentral φ (BialgHom.mapDomain π t)
  intro x hx
  have hx' : x ∈ RingHom.ker q.ofConv := hle (TauCeti.HopfIdeal.mem_toIdeal.mpr hx)
  rw [RingHom.mem_ker] at hx'
  exact TauCeti.HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx')

end LocalDensityMass.Foundations.ReductiveGroups
