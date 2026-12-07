import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.RetainedSubgroupOrbitAction
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.CyclicOrbitChartComparison
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.ClosedDualOrbitBorel
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.NormalizerDualLineWeight

/-! Stability of the affine charts under the whole centralizer action. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry TopologicalSpace TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitChartStability

open AffineEtaleReduction RetainedSubgroupOrbitDescent RetainedSubgroupOrbitAction
  CyclicOrbitChartComparison DualWeightChartPullback ClosedDualOrbitBorel
  NormalizerDualLineWeight CyclicOrbitSpan ExtremalWeightComponents

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] TauCeti.Comodule.dual

universe u

private abbrev reversedTarget {B : Scheme.{u}} (O P : Over B) : Over B :=
  Over.mk (pullback.snd O.hom P.hom ≫ P.hom)

private theorem opens_preimage_injective {X Y : Scheme.{u}} (p : X ⟶ Y)
    (hp : Function.Surjective p) :
    Function.Injective (fun U : Y.Opens ↦ p ⁻¹ᵁ U) := by
  intro U V h
  apply SetLike.coe_injective
  apply Set.preimage_injective.mpr hp
  exact congrArg (fun W : X.Opens ↦ (W : Set X)) h

private theorem preimage_eq_after_swap {B : Scheme.{u}} {O P X : Over B}
    (cover : X ⟶ reversedTarget O P) (d : reversedTarget O P ⟶ O)
    (hp : Function.Surjective cover.left) (U : O.left.Opens)
    (h : (cover.left ≫ d.left) ⁻¹ᵁ U =
      (cover.left ≫ pullback.fst O.hom P.hom) ⁻¹ᵁ U) :
    ((β_ P O).hom.left ≫ d.left) ⁻¹ᵁ U = (snd P O).left ⁻¹ᵁ U := by
  have hd : d.left ⁻¹ᵁ U = (pullback.fst O.hom P.hom) ⁻¹ᵁ U :=
    opens_preimage_injective cover.left hp (by
      simpa only [Scheme.Hom.comp_preimage] using h)
  have hs : (β_ P O).hom.left ≫ pullback.fst O.hom P.hom = (snd P O).left :=
    congrArg (fun f ↦ f.left) (braiding_hom_fst P O)
  rw [Scheme.Hom.comp_preimage, hd, ← Scheme.Hom.comp_preimage, hs]

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "O" => Over.mk (projectiveOrbitToSpec (H := G) m hm)
local notation "q" => toProjectiveOrbit (H := G) m hm
local notation "orbit" => projectiveOrbitMap (H := G)
local notation "ιorbit" => projectiveOrbitι (H := G)
local notation "chart[" W "]" φ:max =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k W))
    (SymmetricAlgebra.ι k (Module.Dual k W) φ)

/-- A weight on the cyclic carrier suffices for stability of the ambient chart once their pullbacks to the group agree. -/
theorem subgroupOrbitAction_preimage_eq_of_cyclic_weight
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V] [Comodule k G V]
    (J : HopfIdeal k G) (v : V) (hv : Module.IsUnimodular k v)
    (b : Module.Dual k M) (ψ : Module.Dual k V) (χ : GroupLike k (G ⧸ J.toIdeal))
    (hχ : ψ ∈ J.weightSpace (Module.Dual k V) χ)
    (hchart : orbit m hm ⁻¹ᵁ chart[M] b = orbit v hv ⁻¹ᵁ chart[V] ψ) :
    (subgroupOrbitAction G J m hm).left ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] b) =
      (snd (affine (A := k) (G ⧸ J.toIdeal)) (O)).left ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] b) := by
  let p := subgroupOrbitCover G m hm J
  let d := (existsUnique_subgroupOrbitFactor G m hm J).choose
  let S := affine (A := k) (G ⧸ J.toIdeal)
  let l := Spec.map (CommRingCat.ofHom (subgroupLeftMul J).toRingHom)
  let r := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : G →ₐ[k] (G ⧸ J.toIdeal) ⊗[k] G).toRingHom)
  have htriangle : p ≫ d = subgroupOrbitSender G m hm J :=
    (existsUnique_subgroupOrbitFactor G m hm J).choose_spec.1
  have hl : p.left ≫ d.left = l ≫ q :=
    congrArg (fun f ↦ f.left) htriangle
  have hpb := subgroupOrbitCover_isPullback G m hm J
  have hr : p.left ≫ pullback.fst (O).hom S.hom = r ≫ q := hpb.w
  have hp : Surjective p.left := MorphismProperty.of_isPullback (P := @Surjective) hpb.flip
    (instSurjectiveToProjectiveOrbit (H := G) m hm)
  have hcyclic : (l ≫ orbit v hv) ⁻¹ᵁ chart[V] ψ = (r ≫ orbit v hv) ⁻¹ᵁ chart[V] ψ :=
    projectiveOrbitMap_preimage_basicOpen_ι_subgroupLeftMul J χ ψ hχ v hv
  have h : (p.left ≫ d.left) ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] b) =
      (p.left ≫ pullback.fst (O).hom S.hom) ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] b) := by
    rw [hl, hr]
    exact retained_chart_pullbacks_eq_of_cyclic G l r m hm b v hv ψ hchart hcyclic
  change (((β_ S (O)).hom.left ≫ 𝟙 _) ≫ d.left) ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] b) = _
  rw [Category.comp_id]
  exact preimage_eq_after_swap p d (@Scheme.Hom.surjective _ _ p.left hp) _ h

variable {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

local notation "N" => BialgHom.normalizerPoints π hπ
local notation "J" => BialgHom.centralizerHopfIdeal π
local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "act[" W "]" => basePointsRepresentation (R := k) (H := G) W

/-- The same ambient covectors give an affine open cover and preserve each open
under the whole maximal-torus centralizer. -/
theorem exists_normalizer_stable_affine_chart_cover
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
        (subgroupOrbitAction G J m hm).left ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] (φ n)) =
          (snd (affine (A := k) (G ⧸ (J).toIdeal)) (O)).left ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] (φ n)) := by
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
    existsUnique_normalizer_centralizer_dual_weight (M := W) G hG π hπ hT
      B' ⟨hB', hB'T⟩ ψ hψne hstab n
  exact subgroupOrbitAction_preimage_eq_of_cyclic_weight G m hm J w hw
    (b.comp (act[M] n.val⁻¹)) (ψ.comp (act[W] n.val⁻¹)) χ hχ (hcompare n).2.2

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitChartStability
