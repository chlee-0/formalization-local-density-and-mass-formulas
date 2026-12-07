import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelProjectiveFixedPoints
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitWeightFixed
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

/-! # Normalizer transport among fixed points of the retained orbit

The full kernel quotient gives exactly the image of the torus point
map. This identifies the fixed weight-line point with the fixed-point set
used for Borel cosets. Normalizer representatives of two fixed points then
give a translation from the first to the second.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti TauCeti.Comodule WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.WeightLineNormalizerTransport

/-- Two translates of one point are related by the quotient of their translating elements. -/
theorem exists_translate_between_of_common_origin {P S : Type*} [Group P]
    (act : P → S → S) (hmul : ∀ g h z, act (g * h) z = act g (act h z))
    (z x y : S) (hx : ∃ a, act a z = x) (hy : ∃ b, act b z = y) :
    ∃ g, act g x = y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, ← hmul, mul_assoc, inv_mul_cancel, mul_one, hb]

open BorelProjectiveFixedPoints ProjectiveOrbitWeightFixed

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) {X : Type u} [CommGroup X]
  (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
  {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "Y" => projectiveOrbitScheme (H := G) m hm
local notation "N" => BialgHom.normalizerPoints π hπ

/-- A retained-orbit weight line is fixed by the rational points of the whole torus quotient. -/
theorem weight_line_mem_fixedClosedPoints {χ : X} (v : M) (hv : Module.IsUnimodular k v)
    (hvχ : v ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ) (x : Y)
    (hx : projectiveOrbitι (H := G) m hm x = projectiveOrbitMap (H := G) v hv
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k G))) :
    ∃ hc : x ∈ closedPoints Y, ⟨x, hc⟩ ∈ fixedClosedPoints G m hm T := by
  obtain ⟨hc, hfix⟩ := closed_fixed_of_weight_line π m hm v hv hvχ x hx
  refine ⟨hc, ?_⟩
  intro t
  let q : G.obj ⟶ _root_.CommHopfAlgCat.of k (MonoidAlgebra k X) := _root_.CommHopfAlgCat.ofHom π
  have hq : Function.Surjective q.hom := hπ
  let t₀ : WithConv (G →ₐ[k] k) := t.val
  have ht : t₀ ∈ ((CommHopfAlgCat.Hom.mapPointsFunctor q).app (CommAlgCat.of k k)).hom.range := by
    rw [← HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range_mapPointsFunctor q hq]
    exact t.property
  obtain ⟨s, hs⟩ := ht
  change BialgHom.mapDomain π s = t₀ at hs
  change (projectiveOrbitTranslation (H := G) m hm t₀).hom x = x
  rw [← hs]
  exact hfix s

/-- The normalizer translations act transitively between the fixed closed points. -/
theorem exists_normalizer_translate_between_fixedClosedPoints [CharP k 2]
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (hBT : B ∈ BorelNormalizerFamily.borelsContaining G T)
    {x y : closedPoints Y} (hx : x ∈ fixedClosedPoints G m hm T)
    (hy : y ∈ fixedClosedPoints G m hm T) :
    ∃ n : N, (projectiveOrbitTranslation (H := G) m hm n.val).hom x.val = y.val := by
  let a (n : N) (z : Y) : Y := (projectiveOrbitTranslation (H := G) m hm n.val).hom z
  have hmul (g h : N) (z : Y) : a (g * h) z = a g (a h z) := by
    change (projectiveOrbitTranslation (H := G) m hm (g.val * h.val)).hom z = _
    rw [projectiveOrbitTranslation_mul]
    rfl
  exact exists_translate_between_of_common_origin a hmul (orbitPoint G m hm 1) x.val y.val
    (exists_normalizer_translate_of_mem_fixedClosedPoints G π hπ m hm hT B hB hBT hx)
    (exists_normalizer_translate_of_mem_fixedClosedPoints G π hπ m hm hT B hB hBT hy)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.WeightLineNormalizerTransport
