import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralizerTorusConnected
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacy
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation

/-! # The centralizer of a maximal torus lies in every Borel (background for Milne 17.61(a))
containing it (Milne 17.29), under the solvability and torus conjugacy hypotheses

* `comp_pointConjugationAlgHom_conj_eq_of_le_conjugate`,
 `centralizerHopfIdeal_le_ker_conj_of_le_conjugate` (any commutative ring `R`): if a
 rational point `h` normalizes the whole kernel `T = ker π` (`T ≤ T.conjugate h`), then
 conjugation `x ↦ h⁻¹ x h` preserves the rational points of the whole centralizer.
* `centralizer_le_of_isBorel_of_solvable_of_torusConjugacy` (Milne 17.29): for `K`
 algebraically closed, `L` smooth and geometrically connected, `π` surjective with maximal-torus
 kernel `T`, every Borel `B` with `B ≤ T` (that is, `T ⊆ B`) satisfies
 `B ≤ centralizerHopfIdeal π` (that is, `C_G(T) ⊆ B`).
 CONDITIONAL on two explicit premises, not proved here:
 - `hS` (Milne 17.28): the whole centralizer quotient is geometrically solvable;
 - `hI2` (Milne 16.33(d)): for every Borel `B'` and maximal tori `T₁`, `T₂` with
 `B' ≤ T₁` and `B' ≤ T₂`, some rational point `b` of `B'` satisfies
 `T₁.conjugate b = T₂`
 (whole ideals; `I.conjugate g` cuts out `g K g⁻¹`).
Ideal order is reversed: `J ≤ I` means that the subgroup of `J` contains the subgroup of `I`.
The final inclusion is recovered from rational points by TauCeti point separation, using that the
centralizer quotient is reduced (it is smooth: smoothness and connectedness of the centralizer). No reductivity premise.
-/

open CategoryTheory WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section Normalizer

variable {R H X : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommGroup X]

/-- If `h` normalizes the whole kernel of the surjection `π` and
conjugation by `x` fixes `π`, then conjugation by `h⁻¹ x h` fixes `π`. -/
theorem comp_pointConjugationAlgHom_conj_eq_of_le_conjugate (π : H →ₐc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) {h x : WithConv (H →ₐ[R] R)}
    (hh : HopfIdeal.kerOfSurjective π hπ ≤ (HopfIdeal.kerOfSurjective π hπ).conjugate h)
    (hx : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom x) = π.toAlgHom) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (h⁻¹ * x * h)) = π.toAlgHom := by
  apply AlgHom.ext
  intro z
  have hinv : HopfAlgebra.pointConjugationAlgHom h
      (HopfAlgebra.pointConjugationAlgHom h⁻¹ z) = z := by
    have e := AlgHom.congr_fun (HopfAlgebra.pointConjugationAlgHom_mul h⁻¹ h) z
    simpa using e.symm
  have hw : π (HopfAlgebra.pointConjugationAlgHom x (HopfAlgebra.pointConjugationAlgHom h⁻¹ z) -
      HopfAlgebra.pointConjugationAlgHom h⁻¹ z) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun hx _
  have hw' := HopfIdeal.mem_conjugate.mp (hh ((HopfIdeal.mem_kerOfSurjective π hπ).mpr hw))
  rw [HopfIdeal.mem_kerOfSurjective, map_sub, map_sub, sub_eq_zero, hinv] at hw'
  rw [mul_assoc, HopfAlgebra.pointConjugationAlgHom_mul, HopfAlgebra.pointConjugationAlgHom_mul]
  exact hw'

/-- If `h` normalizes the whole kernel of `π`, then `x ↦ h⁻¹ x h` preserves the
rational points of the whole centralizer of `π`. -/
theorem centralizerHopfIdeal_le_ker_conj_of_le_conjugate (π : H →ₐc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) {h x : WithConv (H →ₐ[R] R)}
    (hh : HopfIdeal.kerOfSurjective π hπ ≤ (HopfIdeal.kerOfSurjective π hπ).conjugate h)
    (hx : (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker x.ofConv) :
    (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (h⁻¹ * x * h).ofConv :=
  (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π _).mpr
    (comp_pointConjugationAlgHom_conj_eq_of_le_conjugate π hπ hh
      ((BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π x).mp hx))

end Normalizer

section Borel

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Over the value algebra `K` itself, the structure map is the identity on rational points. -/
private theorem mapValue_ofId_self {L : Type u} [CommRing L] [_root_.HopfAlgebra K L]
    (g : WithConv (L →ₐ[K] K)) :
    AlgHom.mapValue (H := L) (Algebra.ofId K (CommAlgCat.of K K)) g = g := by
  apply ofConv_injective
  rw [AlgHom.mapValue_apply, ofConv_toConv]
  exact AlgHom.ext fun _ ↦ rfl

/-- Rational points of a Hopf ideal, as vanishing of the ideal. -/
private theorem mem_points_iff_le_ker {L : FiniteTypeCommHopfAlgCat.{u, u} K}
    (I : HopfIdeal K L) (g : WithConv (L →ₐ[K] K)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) I
        (CommAlgCat.of K K) ↔
      I.toIdeal ≤ RingHom.ker g.ofConv := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  exact ⟨fun h x hx ↦ RingHom.mem_ker.mpr (h x (HopfIdeal.mem_toIdeal.mp hx)),
    fun h x hx ↦ RingHom.mem_ker.mp (h (HopfIdeal.mem_toIdeal.mpr hx))⟩

/-- **Milne 17.29, assuming `hS` and `hI2`.** For `K` algebraically closed,
`G = Spec L` smooth and geometrically connected, and `π` surjective with maximal-torus kernel
`T`, the whole centralizer `C_G(T)` lies in every Borel subgroup `B` containing `T`:
`B ≤ T` implies `B ≤ centralizerHopfIdeal π`. -/
theorem centralizer_le_of_isBorel_of_solvable_of_torusConjugacy
    (L : FiniteTypeCommHopfAlgCat.{u, u} K) [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj) {X : Type u} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hS : geometricallySolvablePointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj)
    (hI2 : ∀ B' T₁ T₂ : HopfIdeal K L, HopfIdeal.IsBorelOverAlgClosed K L B' →
      HopfIdeal.IsMaximalTorus K L.obj T₁ → HopfIdeal.IsMaximalTorus K L.obj T₂ →
      B' ≤ T₁ → B' ≤ T₂ →
      ∃ b : WithConv (L →ₐ[K] K),
        b ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) B'
          (CommAlgCat.of K K) ∧
          T₁.conjugate b = T₂)
    {B : HopfIdeal K L} (hB : HopfIdeal.IsBorelOverAlgClosed K L B)
    (hBT : B ≤ HopfIdeal.kerOfSurjective π hπ) :
    B ≤ BialgHom.centralizerHopfIdeal π := by
  -- `C` is a Borel candidate, hence contained in a Borel `B'`.
  have hcand := isBorelCandidate_centralizer_of_isMaximalTorus_of_solvable L hL π hπ hT hS
  obtain ⟨B', hB'C, hB'min⟩ := HopfIdeal.exists_minimal_isBorelCandidate_le L hcand
  have hB' : HopfIdeal.IsBorelOverAlgClosed K L B' :=
    (HopfIdeal.isBorelOverAlgClosed_iff K L B').mpr ⟨inferInstance, hB'min⟩
  -- Borel conjugacy: `B = g B' g⁻¹`.
  obtain ⟨g, hg⟩ := isBorelOverAlgClosed_exists_conjugate_eq hB' hB
  -- `T ⊆ C ⊆ B'`, so `gTg⁻¹ ⊆ B`; it is a maximal torus.
  have hCT := BialgHom.centralizerHopfIdeal_le_kerOfSurjective π hπ
  have hBTg : B ≤ (HopfIdeal.kerOfSurjective π hπ).conjugate g := by
    rw [← hg]
    exact HopfIdeal.conjugate_mono g (hB'C.trans hCT)
  have hTg : HopfIdeal.IsMaximalTorus K L.obj ((HopfIdeal.kerOfSurjective π hπ).conjugate g) :=
    HopfIdeal.IsMaximalTorus.conjugate (H := L) hT g
  -- Torus conjugacy gives `b ∈ B(K)` with `b (gTg⁻¹) b⁻¹ = T`; put `h = b * g`.
  obtain ⟨b, hbB, hb⟩ := hI2 B _ _ hB hTg hT hBTg hBT
  have hTh : (HopfIdeal.kerOfSurjective π hπ).conjugate (b * g) =
      HopfIdeal.kerOfSurjective π hπ := by
    rw [HopfIdeal.conjugate_mul]
    exact hb
  have hB'h : B'.conjugate (b * g) = B.conjugate b := by
    rw [HopfIdeal.conjugate_mul, hg]
  -- Recover the whole inclusion from rational points: the centralizer quotient is reduced.
  have hsm : Algebra.Smooth K (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of K L)
      (BialgHom.centralizerHopfIdeal π)) :=
    (smoothCommHopfAlgProperty_iff _).mp (smooth_quotient_centralizer L π)
  have : IsReduced (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of K L)
      (BialgHom.centralizerHopfIdeal π)) :=
    isReduced_of_smooth K _
  apply HopfIdeal.le_of_quotientPointsSubgroup_le (K := K) (H := _root_.CommHopfAlgCat.of K L)
  intro x hx
  -- `y = h⁻¹ x h` lies in `C(K) ⊆ B'(K)`.
  have hxC := (mem_points_iff_le_ker _ x).mp hx
  have hyC := centralizerHopfIdeal_le_ker_conj_of_le_conjugate π hπ (h := b * g) hTh.ge hxC
  have hyB' : (b * g)⁻¹ * x * (b * g) ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) B'
        (CommAlgCat.of K K) :=
    (mem_points_iff_le_ker B' _).mpr
      (le_trans (fun y hy ↦ HopfIdeal.mem_toIdeal.mpr (hB'C (HopfIdeal.mem_toIdeal.mp hy)))
        hyC)
  -- Hence `x ∈ (h B' h⁻¹)(K) = (b B b⁻¹)(K)`.
  have hxconj := (CommHopfAlgCat.pointConjugation_mem_conjugate_iff B' (b * g)
    (CommAlgCat.of K K) _).mpr hyB'
  rw [mapValue_ofId_self, hB'h] at hxconj
  have hxb : x ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L)
      (B.conjugate b) (CommAlgCat.of K K) := by
    convert hxconj using 1
    simp [mul_assoc]
  -- Hence `b⁻¹ x b ∈ B(K)`, and `x = b (b⁻¹ x b) b⁻¹ ∈ B(K)`.
  have hz : b⁻¹ * x * b ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) B
        (CommAlgCat.of K K) := by
    apply (CommHopfAlgCat.pointConjugation_mem_conjugate_iff B b (CommAlgCat.of K K) _).mp
    rw [mapValue_ofId_self]
    convert hxb using 1
    simp [mul_assoc]
  have hmem := Subgroup.mul_mem _ (Subgroup.mul_mem _ hbB hz) (Subgroup.inv_mem _ hbB)
  convert hmem using 1
  simp [mul_assoc]

end Borel


end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
