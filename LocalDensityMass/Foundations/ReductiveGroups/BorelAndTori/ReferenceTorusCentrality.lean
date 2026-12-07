import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-! # The reference torus is the torus, and it is central (background for Milne 17.61(a))

Setting: `K` a field, `L` a finite-type commutative Hopf algebra (`G = Spec L`), `π : L → K[X]`
surjective with WHOLE kernel `T = kerOfSurjective π hπ`, and a Hopf ideal `J` with
`hIJ : centralizerHopfIdeal π ≤ J` (so `V(J) ⊆ C_G(T)`). `θ : L → K[Y]` is an ARBITRARY surjection;
`Y` lives in its own universe. Rational points are `WithConv (L →ₐ[K] K)`.

* `conjugate_eq_self`: for EVERY `K`-point `a` of `V(J)`, `T.conjugate a = T`.
* `ker_eq_torus`: if moreover `T.conjugate a = ker θ` (the Borel torus comparison conclusion form), then `ker θ = T`.
* `exists_mapDomain_eq_of_vanishing`: a point of `G` vanishing on `T` comes from a point of `D(X)`.
  Follows the argument of `BialgHom.exists_mapDomain_eq_of_forall_mem_kerOfSurjective`
  (private upstream, TauCeti, Apache-2.0).
* `theta_factor`: if `ker θ = T`, every point `mapDomain θ t` is a point `mapDomain π t'`.
* `mapDomain_mem_points`: if `ker θ = T` and `J ≤ T`, every `mapDomain θ t` is a `K`-point of `V(J)`.
* `commute_of_theta`: if `ker θ = T`, every `mapDomain θ t` commutes with every `K`-point of `V(J)`.

No characteristic, no algebraic closure, no Borel, no torus maximality. -/

open CategoryTheory WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ReferenceTorusCentrality

universe u v

variable {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
  (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)

/-- **Conjugation by a `K`-point of `V(J)` fixes the torus** (`centralizerHopfIdeal π ≤ J`). -/
theorem conjugate_eq_self {J : HopfIdeal K L} (hIJ : BialgHom.centralizerHopfIdeal π ≤ J)
    {a : WithConv (L →ₐ[K] K)}
    (ha : a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) J
      (CommAlgCat.of K K)) :
    (HopfIdeal.kerOfSurjective π hπ).conjugate a = HopfIdeal.kerOfSurjective π hπ := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at ha
  have hle : (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker a.ofConv := fun x hx ↦
    RingHom.mem_ker.mpr (ha x (hIJ (HopfIdeal.mem_toIdeal.mp hx)))
  have hcomp := (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π a).mp hle
  have h1 : ∀ x : L, π (HopfAlgebra.pointConjugationAlgHom a x) = π x := fun x ↦
    AlgHom.congr_fun hcomp x
  ext x
  rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective, h1 x]

/-- **The reference torus is the torus**: `T.conjugate a = ker θ` for a `K`-point `a` of `V(J)` gives
`ker θ = T` (whole Hopf ideals). -/
theorem ker_eq_torus {J : HopfIdeal K L} (hIJ : BialgHom.centralizerHopfIdeal π ≤ J)
    {Y : Type v} [CommGroup Y] (θ : L →ₐc[K] MonoidAlgebra K Y) (hθ : Function.Surjective θ)
    {a : WithConv (L →ₐ[K] K)}
    (ha : a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) J
      (CommAlgCat.of K K))
    (hconj : (HopfIdeal.kerOfSurjective π hπ).conjugate a = HopfIdeal.kerOfSurjective θ hθ) :
    HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.kerOfSurjective π hπ :=
  hconj.symm.trans (conjugate_eq_self L π hπ hIJ ha)

/-- A point of `G` vanishing on `T = ker π` is the image of a point of `D(X)`. -/
theorem exists_mapDomain_eq_of_vanishing {A : Type*} [CommRing A] [Algebra K A]
    (g : WithConv (L →ₐ[K] A))
    (hg : ∀ x : L, x ∈ HopfIdeal.kerOfSurjective π hπ → g.ofConv x = 0) :
    ∃ t : WithConv (MonoidAlgebra K X →ₐ[K] A), BialgHom.mapDomain π t = g := by
  let I := HopfIdeal.kerOfSurjective π hπ
  let g' : L ⧸ I.toIdeal →ₐ[K] A :=
    Ideal.Quotient.liftₐ I.toIdeal g.ofConv fun x hx ↦ hg x (HopfIdeal.mem_toIdeal.mp hx)
  refine ⟨toConv (g'.comp (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom.toAlgHom), ?_⟩
  apply ofConv_injective
  ext x
  have he : (HopfIdeal.kerLiftBialgEquiv π hπ).symm (π x) = Ideal.Quotient.mk I.toIdeal x := by
    apply EquivLike.injective (HopfIdeal.kerLiftBialgEquiv π hπ)
    rw [(HopfIdeal.kerLiftBialgEquiv π hπ).apply_symm_apply,
      HopfIdeal.kerLiftBialgEquiv_apply, HopfIdeal.kerLiftBialgHom_mk]
  have hlift := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I.toIdeal g.ofConv
    fun y hy ↦ hg y (HopfIdeal.mem_toIdeal.mp hy)) x
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hlift
  simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    BialgEquiv.toBialgHom_eq_coe, BialgEquiv.coe_toBialgHom, he]
  exact hlift

/-- **Points through `θ` are points through `π`** when `ker θ = T`. -/
theorem theta_factor {Y : Type v} [CommGroup Y] (θ : L →ₐc[K] MonoidAlgebra K Y)
    (hθ : Function.Surjective θ)
    (hker : HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.kerOfSurjective π hπ)
    (t : WithConv (MonoidAlgebra K Y →ₐ[K] K)) :
    ∃ t' : WithConv (MonoidAlgebra K X →ₐ[K] K),
      BialgHom.mapDomain π t' = BialgHom.mapDomain θ t := by
  refine exists_mapDomain_eq_of_vanishing L π hπ _ fun x hx ↦ ?_
  rw [← hker, HopfIdeal.mem_kerOfSurjective] at hx
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
  change t.ofConv (θ x) = 0
  rw [hx, map_zero]

/-- **Points through `θ` lie in `V(J)`** when `ker θ = T` and `J ≤ T`. -/
theorem mapDomain_mem_points {J : HopfIdeal K L} (hJT : J ≤ HopfIdeal.kerOfSurjective π hπ)
    {Y : Type v} [CommGroup Y] (θ : L →ₐc[K] MonoidAlgebra K Y) (hθ : Function.Surjective θ)
    (hker : HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.kerOfSurjective π hπ)
    (t : WithConv (MonoidAlgebra K Y →ₐ[K] K)) :
    BialgHom.mapDomain θ t ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) J
      (CommAlgCat.of K K) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  have hx' : x ∈ HopfIdeal.kerOfSurjective θ hθ := by
    rw [hker]
    exact hJT hx
  rw [HopfIdeal.mem_kerOfSurjective] at hx'
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
  change t.ofConv (θ x) = 0
  rw [hx', map_zero]

/-- **Centrality**: when `ker θ = T`, every point `mapDomain θ t` commutes with every `K`-point of
`V(J)` (`centralizerHopfIdeal π ≤ J`). -/
theorem commute_of_theta {J : HopfIdeal K L} (hIJ : BialgHom.centralizerHopfIdeal π ≤ J)
    {Y : Type v} [CommGroup Y] (θ : L →ₐc[K] MonoidAlgebra K Y) (hθ : Function.Surjective θ)
    (hker : HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.kerOfSurjective π hπ)
    {b : WithConv (L →ₐ[K] K)}
    (hb : b ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) J
      (CommAlgCat.of K K))
    (t : WithConv (MonoidAlgebra K Y →ₐ[K] K)) :
    Commute (BialgHom.mapDomain θ t) b := by
  obtain ⟨t', ht'⟩ := theta_factor L π hπ θ hθ hker t
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hb
  have hle : (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker b.ofConv := fun x hx ↦
    RingHom.mem_ker.mpr (hb x (hIJ (HopfIdeal.mem_toIdeal.mp hx)))
  have h := BialgHom.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π hle
    (AlgHom.id K K) t'
  rw [AlgHom.mapValue_id, MonoidHom.id_apply, ht'] at h
  exact h.symm

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ReferenceTorusCentrality
