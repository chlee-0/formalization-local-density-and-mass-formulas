import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ExteriorFlagOrbitProper
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitLineTransport
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitRightTranslation
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.SupportedWeightOrbitSpecialization
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.TransportedWeightCovector
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.WeightLineNormalizerTransport

/-! Fixed points from least supported weights on the retained primal orbit. -/

noncomputable section

open AlgebraicGeometry TopologicalSpace TauCeti TauCeti.Comodule WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedOrbitWeightSpecialization

open BorelProjectiveFixedPoints ExtremalWeightComponents ProjectiveOrbitRightTranslation
  SupportedWeightOrbitSpecialization WeightLineNormalizerTransport

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  [IrreducibleSpace (PrimeSpectrum G)] {X : Type u} [CommGroup X]
  (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "N" => BialgHom.normalizerPoints π hπ
local notation "Y" => projectiveOrbitScheme (H := G) m hm
local notation "ρ" => basePointsRepresentation (H := G) M
local notation "component" => components (BialgHom.toCoalgHom π)
local notation "unitPoint" => AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)

/-- The least component of a rational translate of the retained vector
is represented by a fixed closed point of the same orbit scheme. -/
theorem exists_fixedPoint_of_leastSupportedWeight
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (σ : X →* Multiplicative ℤ)
    (hσ : Set.InjOn (fun χ => (σ χ).toAdd)
      (activeWeights (V := M) π.toCoalgHom : Set X))
    (g : WithConv (G →ₐ[k] k)) :
    ∃ j ∈ (component (ρ g m)).support,
      (∀ j' ∈ (component (ρ g m)).support, j' ≠ j → (σ j).toAdd < (σ j').toAdd) ∧
      ∃ hw : Module.IsUnimodular k (component (ρ g m) j),
        ∃ y : closedPoints Y, y ∈ fixedClosedPoints G m hm T ∧
          projectiveOrbitι (H := G) m hm y.val =
            projectiveOrbitMap (H := G) (component (ρ g m) j) hw unitPoint := by
  let v := ρ g m
  let hv : Module.IsUnimodular k v := unimodular_of_group_action ρ g hm
  obtain ⟨j, hj, hleast, hweight, ψ, hψ, hclosure⟩ :=
    exists_leastSupportedWeight_counitPoint_mem_closure π σ hσ v hv
  let w := component v j
  have hw : Module.IsUnimodular k w := Module.isUnimodular_of_apply_eq_one (f := ψ) hψ
  have hclosed := (ExteriorFlagOrbitProper.properAndClosedRangeOfBorelStabilizer
    G B hB m hm hline).2
  have hr := ProjectiveOrbitRightTranslation.range_projectiveOrbitMap_basePointsRepresentation
    (H := G) g m hm
  change Set.range (projectiveOrbitMap (H := G) v hv) =
    Set.range (projectiveOrbitMap (H := G) m hm) at hr
  change projectiveOrbitMap (H := G) w hw unitPoint ∈
    closure (Set.range (projectiveOrbitMap (H := G) v hv)) at hclosure
  rw [hr, hclosed.closure_eq, ← range_projectiveOrbitι (H := G) m hm] at hclosure
  obtain ⟨y, hy⟩ := hclosure
  obtain ⟨hyc, hyf⟩ := weight_line_mem_fixedClosedPoints G π hπ m hm w hw hweight y hy
  exact ⟨j, hj, hleast, hw, ⟨y, hyc⟩, hyf, hy⟩

/-- A fixed reference weight line in the retained orbit gives a nonvanishing
normalizer-translated chart form at each rational translate of the vector. -/
theorem exists_normalizer_chart_covector_ne_zero [CharP k 2]
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (σ : X →* Multiplicative ℤ)
    (hσ : Set.InjOn (fun χ => (σ χ).toAdd)
      (activeWeights (V := M) π.toCoalgHom : Set X))
    (g : WithConv (G →ₐ[k] k))
    {i : X} (a : M) (ha : Module.IsUnimodular k a)
    (hwa : a ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom i)
    (η : Module.Dual k M) (hη : η a ≠ 0)
    (x : closedPoints Y) (hxf : x ∈ fixedClosedPoints G m hm T)
    (hx : projectiveOrbitι (H := G) m hm x.val =
      projectiveOrbitMap (H := G) a ha unitPoint) :
    ∃ n : N, ((η.comp (projection π.toCoalgHom i)).comp (ρ (n.val)⁻¹)) (ρ g m) ≠ 0 := by
  obtain ⟨j, hj, -, hw, y, hyf, hy⟩ :=
    exists_fixedPoint_of_leastSupportedWeight G π hπ m hm B hB hline σ hσ g
  obtain ⟨n, hn⟩ := exists_normalizer_translate_between_fixedClosedPoints
    G π hπ m hm hT B hline ⟨hB, hBT⟩ hxf hyf
  have hspan := (ProjectiveOrbitLineTransport.projectiveOrbitTranslation_apply_eq_iff_span_eq
    m hm n.val a (component (ρ g m) j) ha hw x.val y.val hx hy).mp hn
  have hj₀ : component (ρ g m) j ≠ 0 := Finsupp.mem_support_iff.mp hj
  rw [components_apply] at hspan hj₀
  exact ⟨n, (TransportedWeightCovector.normalizer_covector_ne_zero_of_span_eq
    π hπ n η hwa hη hj₀ hspan.symm).2⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedOrbitWeightSpecialization
