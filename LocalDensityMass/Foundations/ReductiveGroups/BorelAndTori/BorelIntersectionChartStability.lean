import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.ReducedBorelIntersection
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.RetainedSubgroupOrbitChartStability

/-! The ambient charts are stable under the whole intersection of
the Borels containing the given torus. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry TopologicalSpace TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionChartStability

open AffineEtaleReduction RetainedSubgroupOrbitAction RetainedSubgroupOrbitChartStability
  CyclicOrbitChartComparison ClosedDualOrbitBorel NormalizerDualLineWeight
  CyclicOrbitSpan ExtremalWeightComponents ReducedBorelIntersection

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] TauCeti.Comodule.dual

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X)
  (hπ : Function.Surjective π)
  {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]

local notation "N" => BialgHom.normalizerPoints π hπ
local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "I" => intersectionHopfIdeal G T
local notation "act[" W "]" => basePointsRepresentation (R := k) (H := G) W

/-- The conjugate Borel detects the weight of each translated covector for the whole intersection. -/
theorem existsUnique_normalizer_intersection_dual_weight
    (B : HopfIdeal k G) (hB : B ∈ BorelNormalizerFamily.borelsContaining G T)
    (ψ : Module.Dual k M) (hψ : ψ ≠ 0) (hstab : (k ∙ ψ).stabilizerHopfIdeal G ≤ B)
    (n : N) :
    let φ := ψ.comp (act[M] n.val⁻¹)
    (k ∙ φ).stabilizerHopfIdeal G ≤ I ∧
      ∃! χ : GroupLike k (G ⧸ (I).toIdeal), φ ∈ (I).weightSpace (Module.Dual k M) χ := by
  dsimp only
  rw [← dual_action_eq_comp_inv G ψ n.val]
  have hBn := (BorelNormalizerFamily.conjugate_mem_borelsContaining_iff G π hπ n B).mpr hB
  have hsub := (stabilizerHopfIdeal_span_action_le_conjugate_borel G ψ n.val B hB.1 hstab).trans
    (borel_le_intersectionHopfIdeal G T ⟨B.conjugate n.val, hBn⟩)
  have hne : act[Module.Dual k M] n.val ψ ≠ 0 := by
    intro h
    have hz := congrArg (act[Module.Dual k M] n.val⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at hz
    exact hψ hz
  exact ⟨hsub, LineStabilizerWeight.existsUnique_dual_weight_of_stabilizer_le _ _ hne hsub⟩

variable [_root_.IsReduced G] (m : M) (hm : Module.IsUnimodular k m)

local notation "O" => Over.mk (projectiveOrbitToSpec (H := G) m hm)
local notation "ιorbit" => projectiveOrbitι (H := G)
local notation "chart[" W "]" φ:max =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k W))
    (SymmetricAlgebra.ι k (Module.Dual k W) φ)

/-- The normalizer family covers the retained orbit by affine opens stable
under the action of the whole Borel intersection. -/
theorem exists_intersection_stable_affine_chart_cover
    [IrreducibleSpace (PrimeSpectrum G)] [Algebra.Smooth k G] [CharP k 2]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B) :
    ∃ b : Module.Dual k M,
      let φ (n : N) := b.comp (act[M] n.val⁻¹)
      (⨆ n, (ιorbit m hm ⁻¹ᵁ chart[M] (φ n))) = ⊤ ∧
      ∀ n : N, IsAffineOpen ((ιorbit m hm ⁻¹ᵁ chart[M] (φ n))) ∧
        Function.Surjective ((ιorbit m hm).app (chart[M] (φ n))) ∧
        (subgroupOrbitAction G I m hm).left ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] (φ n)) =
          (snd (affine (A := k) (G ⧸ (I).toIdeal)) (O)).left ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] (φ n)) := by
  let W := cyclicSubcomodule (k := k) (H := G) m
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  let : Module.Finite k W := cyclicSubcomodule_finite (H := G) m
  let w : W := cyclicVector (k := k) (H := G) m
  let hw : Module.IsUnimodular k w := cyclicVector_isUnimodular (H := G) m hm
  obtain ⟨i, θ, hψ, b, hclosed, -, hcompare, -, hcover, haffine⟩ :=
    exists_closedDual_normalizer_affine_chart_cover G π hπ hG hT B hB hBT m hm hline
  let ψ : Module.Dual k W := θ.comp (projection (V := W) π.toCoalgHom i)
  obtain ⟨B', hB', hstab, hB'T⟩ :=
    exists_borel_of_closed_projected_covector_orbit (M := W) G π hπ hT B hB i θ hψ hclosed
  have hψne : ψ ≠ 0 := by
    have hu : Module.IsUnimodular k ψ := hψ
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hu
    intro he
    rw [he, map_zero] at hf
    exact zero_ne_one hf
  refine ⟨b, hcover, fun n ↦ ⟨(haffine n).1, (haffine n).2, ?_⟩⟩
  obtain ⟨-, χ, hχ, -⟩ :=
    existsUnique_normalizer_intersection_dual_weight G π hπ B' ⟨hB', hB'T⟩ ψ hψne hstab n
  exact subgroupOrbitAction_preimage_eq_of_cyclic_weight G m hm I w hw
    (b.comp (act[M] n.val⁻¹)) (ψ.comp (act[W] n.val⁻¹)) χ hχ (hcompare n).2.2

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionChartStability
