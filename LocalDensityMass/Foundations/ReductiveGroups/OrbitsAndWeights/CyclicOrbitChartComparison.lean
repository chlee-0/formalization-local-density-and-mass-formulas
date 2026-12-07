import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.CyclicClosedDualOrbit
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitAffineRestriction
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitLinearChartCover
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.RetainedOrbitWeightSpecialization

/-! The orbit charts from the cyclic carrier's closed dual orbit. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti TauCeti.Comodule WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CyclicOrbitChartComparison

open CyclicOrbitSpan ExtremalWeightComponents

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M V : Type u}
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]
  [AddCommGroup V] [Module k V] [Comodule k G V] [Module.Finite k V]

local notation "P" => WithConv (G →ₐ[k] k)
local notation "act[" W "]" => basePointsRepresentation (R := k) (H := G) W
local notation "orbit" => projectiveOrbitMap (H := G)
local notation "ιorbit" => projectiveOrbitι (H := G)
local notation "chart[" W "]" φ:max =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k W))
    (SymmetricAlgebra.ι k (Module.Dual k W) φ)

/-- One extension along the comodule injection compares coefficients and the
pullbacks of every translated chart to the group scheme. -/
theorem exists_ambient_chart_extension
    (f : Comodule.Hom k G V M) (hf : Function.Injective f.toLinearMap)
    (m : M) (hm : Module.IsUnimodular k m) (v : V) (hv : Module.IsUnimodular k v)
    (hfv : f v = m) (ψ : Module.Dual k V) :
    ∃ b : Module.Dual k M, b.comp f.toLinearMap = ψ ∧
      ∀ g : P,
        (b.comp (act[M] g⁻¹)).comp f.toLinearMap = ψ.comp (act[V] g⁻¹) ∧
        Comodule.matrixCoefficient (C := G) (b.comp (act[M] g⁻¹)) m =
          Comodule.matrixCoefficient (C := G) (ψ.comp (act[V] g⁻¹)) v ∧
        orbit m hm ⁻¹ᵁ chart[M] (b.comp (act[M] g⁻¹)) =
          orbit v hv ⁻¹ᵁ chart[V] (ψ.comp (act[V] g⁻¹)) := by
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective hf)
  let b := ψ.comp r
  have hb : b.comp f.toLinearMap = ψ := by
    change (ψ.comp r).comp f.toLinearMap = ψ
    rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]
  refine ⟨b, hb, fun g => ?_⟩
  have hcomm : (act[M] g⁻¹).comp f.toLinearMap = f.toLinearMap.comp (act[V] g⁻¹) :=
    LinearMap.ext fun x => (map_basePointsRepresentation f g⁻¹ x).symm
  have hrestrict : (b.comp (act[M] g⁻¹)).comp f.toLinearMap = ψ.comp (act[V] g⁻¹) := by
    rw [LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc, hb]
  have hcoeff : Comodule.matrixCoefficient (C := G) (b.comp (act[M] g⁻¹)) m =
      Comodule.matrixCoefficient (C := G) (ψ.comp (act[V] g⁻¹)) v := by
    rw [← hfv, Comodule.matrixCoefficient_map f, hrestrict]
  refine ⟨hrestrict, hcoeff, ?_⟩
  simp only [projectiveOrbitMap_preimage_basicOpen_ι, hcoeff]

/-- Equality of two cyclic chart pullbacks along the same maps passes
to the ambient chart of the retained orbit. -/
theorem retained_chart_pullbacks_eq_of_cyclic
    {Z : Scheme} (l r : Z ⟶ Spec (.of G))
    (m : M) (hm : Module.IsUnimodular k m) (b : Module.Dual k M)
    (v : V) (hv : Module.IsUnimodular k v) (ψ : Module.Dual k V)
    (hchart : orbit m hm ⁻¹ᵁ chart[M] b = orbit v hv ⁻¹ᵁ chart[V] ψ)
    (hcyclic : (l ≫ orbit v hv) ⁻¹ᵁ chart[V] ψ = (r ≫ orbit v hv) ⁻¹ᵁ chart[V] ψ) :
    (l ≫ toProjectiveOrbit (H := G) m hm) ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] b) =
      (r ≫ toProjectiveOrbit (H := G) m hm) ⁻¹ᵁ (ιorbit m hm ⁻¹ᵁ chart[M] b) := by
  simp only [← Scheme.Hom.comp_preimage, Category.assoc, toProjectiveOrbit_projectiveOrbitι]
  simp only [Scheme.Hom.comp_preimage, hchart]
  simpa only [Scheme.Hom.comp_preimage] using hcyclic

open CyclicClosedDualOrbit RetainedOrbitWeightSpecialization ProjectiveOrbitLinearChartCover
  ProjectiveOrbitAffineRestriction

attribute [local instance] TauCeti.Comodule.dual

variable {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

local notation "N" => BialgHom.normalizerPoints π hπ
local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "proj" => projection (BialgHom.toCoalgHom π)

set_option maxHeartbeats 1600000 in
/-- One projected form with a closed dual orbit on the cyclic carrier supplies
normalizer translates of an ambient extension covering the orbit
by affine opens with surjective restriction maps. -/
theorem exists_closedDual_normalizer_affine_chart_cover
    [_root_.IsReduced G] [IrreducibleSpace (PrimeSpectrum G)] [Algebra.Smooth k G] [CharP k 2]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (m : M) (hm : Module.IsUnimodular k m)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B) :
    let W := cyclicSubcomodule (k := k) (H := G) m
    let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
    let _ : Module.Finite k W := cyclicSubcomodule_finite (H := G) m
    let w := cyclicVector (k := k) (H := G) m
    let hw := cyclicVector_isUnimodular (H := G) m hm
    ∃ (i : X) (θ : Module.Dual k W) (hψ : Module.IsUnimodular k (θ.comp (proj i)))
        (b : Module.Dual k M),
      let ψ := θ.comp (proj i)
      let φ (n : N) := b.comp (act[M] n.val⁻¹)
      let φW (n : N) := ψ.comp (act[W] n.val⁻¹)
      IsClosed (Set.range (orbit ψ hψ)) ∧
      b.comp W.subtype.toLinearMap = ψ ∧
      (∀ n : N, (φ n).comp W.subtype.toLinearMap = φW n ∧
        Comodule.matrixCoefficient (C := G) (φ n) m =
          Comodule.matrixCoefficient (C := G) (φW n) w ∧
        orbit m hm ⁻¹ᵁ chart[M] (φ n) = orbit w hw ⁻¹ᵁ chart[W] (φW n)) ∧
      (∀ g : P, ∃ n : N, φ n (act[M] g m) ≠ 0) ∧
      (⨆ n, ιorbit m hm ⁻¹ᵁ chart[M] (φ n)) = ⊤ ∧
      ∀ n : N, IsAffineOpen (ιorbit m hm ⁻¹ᵁ chart[M] (φ n)) ∧
        Function.Surjective ((ιorbit m hm).app (chart[M] (φ n))) := by
  dsimp only
  let W := cyclicSubcomodule (k := k) (H := G) m
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  letI : Module.Finite k W := cyclicSubcomodule_finite (H := G) m
  let w : W := cyclicVector (k := k) (H := G) m
  let hw : Module.IsUnimodular k w := cyclicVector_isUnimodular (H := G) m hm
  have hWline : (k ∙ w).stabilizerHopfIdeal G = B :=
    (cyclicVector_stabilizer (H := G) m).trans hline
  obtain ⟨σ, i, a, ha, x, θ, hψ, hσ, hwa, hxf, hx, hη, hdual⟩ :=
    exists_cyclic_projected_covector_closedOrbit G π hπ hG hT B hB hBT m hm hline
  let ψ := θ.comp (proj i)
  let f := W.subtype
  have hf : Function.Injective f.toLinearMap := by
    intro x y hxy
    apply Subtype.ext
    simpa only [f, Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply] using hxy
  have hfw : f w = m := by
    change (w : M) = m
    exact cyclicVector_coe (H := G) m
  obtain ⟨b, hb, hcompare⟩ := exists_ambient_chart_extension G f hf m hm w hw hfw ψ
  let φ (n : N) := b.comp (act[M] n.val⁻¹)
  have hnonzero (g : P) : ∃ n : N, φ n (act[M] g m) ≠ 0 := by
    obtain ⟨n, hn⟩ := exists_normalizer_chart_covector_ne_zero
      G π hπ w hw hT B hB hBT hWline σ hσ g a ha hwa θ hη x hxf hx
    have he := congrArg g.ofConv (hcompare n.val).2.1
    simp only [Comodule.apply_matrixCoefficient] at he
    exact ⟨n, fun hz => hn (he.symm.trans hz)⟩
  have hclosed := (ExteriorFlagOrbitProper.properAndClosedRangeOfBorelStabilizer
    G B hB m hm hline).2
  refine ⟨i, θ, hψ, b, hdual, hb, fun n => hcompare n.val, hnonzero, ?_, ?_⟩
  · exact iSup_projectiveOrbit_linearChart_eq_top (H := G) m hm φ hnonzero
  · intro n
    exact affine_projectiveOrbit_linearChart_of_isClosed_range (H := G) m hm hclosed (φ n)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CyclicOrbitChartComparison
