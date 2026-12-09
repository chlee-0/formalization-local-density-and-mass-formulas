import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.CyclicOrbitSpan
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.DualWeightProjection
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.PrimalDualWeightOrbitSpecialization
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.RetainedOrbitLeastWeightLine
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Rescaling

/-! A closed dual orbit for the projected chart form on the cyclic carrier. -/

noncomputable section

open AlgebraicGeometry TauCeti TauCeti.Comodule WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CyclicClosedDualOrbit

private theorem span_unit_smul_translate {k M P : Type*} [Field k]
    [AddCommGroup M] [Module k M] [Group P] (ρ : P →* Module.End k M)
    (m : M) (g : P) (u : kˣ)
    (hspan : Submodule.span k (Set.range fun t : P => ρ t m) = ⊤) :
    Submodule.span k (Set.range fun t : P => ρ t ((u : k) • ρ g m)) = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  have heval : ρ (t * g⁻¹) ((u : k) • ρ g m) = (u : k) • ρ t m := by
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  have hmem : (u : k) • ρ t m ∈
      Submodule.span k (Set.range fun h : P => ρ h ((u : k) • ρ g m)) :=
    Submodule.subset_span ⟨t * g⁻¹, heval⟩
  have hback := Submodule.smul_mem _ (↑(u⁻¹) : k) hmem
  change ρ t m ∈ Submodule.span k (Set.range fun h : P => ρ h ((u : k) • ρ g m))
  rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hback
  exact hback

private theorem exists_apply_ne_zero_of_span {k M V P : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    (v : P → M) (hspan : Submodule.span k (Set.range v) = ⊤)
    (φ : M →ₗ[k] V) (hφ : φ ≠ 0) : ∃ g, φ (v g) ≠ 0 := by
  by_contra h
  push Not at h
  have hker : Submodule.span k (Set.range v) ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (h g)
  rw [hspan] at hker
  apply hφ
  apply LinearMap.ext
  intro x
  exact LinearMap.mem_ker.mp (hker Submodule.mem_top)

private theorem inv_pairing_apply {X : Type*} [CommGroup X]
    (σ : X →* Multiplicative ℤ) (j : X) :
    ((σ⁻¹) j).toAdd = (σ j⁻¹).toAdd := by
  change ((σ j)⁻¹).toAdd = (σ j⁻¹).toAdd
  exact congrArg Multiplicative.toAdd (map_inv σ j).symm

open ProjectiveOrbitRightTranslation ExtremalWeightComponents DualWeightProjection
  SupportedWeightOrbitSpecialization

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

local notation "P" => WithConv (G →ₐ[k] k)
local notation "unitPoint" => AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)
local notation "ρ" => basePointsRepresentation (R := k) (H := G) M
local notation "orbit" => projectiveOrbitMap (H := G)

/-- Membership of the counit image in the full orbit gives a rational translate and
a unit scalar. The full orbit of that new generator has the same range. -/
theorem unit_smul_translate_and_range_of_counit_mem_range
    (m a : M) (hm : Module.IsUnimodular k m) (ha : Module.IsUnimodular k a)
    (hpoint : orbit a ha unitPoint ∈ Set.range (orbit m hm)) :
    (∃ (g : P) (c : kˣ), a = c • ρ g m) ∧
      Set.range (orbit a ha) = Set.range (orbit m hm) := by
  have hclosedPoint := (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq
    (H := G) (M := M) (orbit a ha unitPoint)).mpr ⟨a, ha, rfl⟩
  have hrep := (Set.ext_iff.mp (range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints
    (H := G) m hm) (orbit a ha unitPoint)).mpr ⟨hpoint, hclosedPoint⟩
  obtain ⟨g, hg⟩ := hrep
  have hid : (1 : P).ofConv = Bialgebra.counitAlgHom k G := by
    simp only [AlgHom.convOne_def, ofConv_toConv, Algebra.ofId_self, AlgHom.id_comp]
  have hpointEq : orbit m hm (AlgHom.kernelPoint g.ofConv) =
      orbit a ha (AlgHom.kernelPoint (1 : P).ofConv) := by
    rw [hid]
    exact hg
  have hspan := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq m hm a ha g 1).mp hpointEq
  rw [map_one, Module.End.one_apply] at hspan
  have hgm := unimodular_of_group_action ρ g hm
  obtain ⟨c, hc⟩ := (hgm.span_singleton_eq_iff a).mp hspan
  refine ⟨⟨g, c, hc.symm⟩, ?_⟩
  subst a
  rw [projectiveOrbitMap_units_smul (ρ g m) c hgm]
  exact ProjectiveOrbitRightTranslation.range_projectiveOrbitMap_basePointsRepresentation
    (H := G) g m hm

attribute [local instance] TauCeti.Comodule.dual

private theorem dual_point_apply (g : P) (θ : Module.Dual k M) (v : M) :
    basePointsRepresentation (R := k) (H := G) (Module.Dual k M) g θ v =
      θ (ρ g⁻¹ v) := by
  have h := apply_matrixCoefficient g (Module.Dual.eval k M v) θ
  rw [matrixCoefficient_dual_eval] at h
  have hinv (z : G) : (g⁻¹).ofConv z = g.ofConv (HopfAlgebra.antipode k z) := by
    rw [WithConv.algHom_inv_def, WithConv.ofConv_toConv, AlgHom.antipodeComp_apply]
  rw [← hinv, apply_matrixCoefficient] at h
  exact h.symm

variable {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X)

local notation "component" => components (BialgHom.toCoalgHom π)
local notation "proj" => projection (BialgHom.toCoalgHom π)
local notation "D" => Module.Dual k M
local notation "ρdual" => basePointsRepresentation (R := k) (H := G) D

/-- A least occurring primal weight on a cyclic carrier gives a projected
covector with nonzero reference pairing and a closed full dual orbit. -/
theorem exists_projected_covector_closedOrbit [IrreducibleSpace (PrimeSpectrum G)]
    (m a : M) (hm : Module.IsUnimodular k m) (ha : Module.IsUnimodular k a)
    (hspan : Submodule.span k (Set.range fun g : P => ρ g m) = ⊤)
    (hpoint : orbit a ha unitPoint ∈ Set.range (orbit m hm))
    (σ : X →* Multiplicative ℤ)
    (hσdual : Set.InjOn (fun χ => ((σ⁻¹) χ).toAdd)
      (activeWeights (V := D) π.toCoalgHom : Set X))
    (i : X) (hwa : a ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom i)
    (hmin : ∀ j, j ≠ i → (∃ g : P, j ∈ (component (ρ g m)).support) →
      (σ i).toAdd < (σ j).toAdd) :
    ∃ (θ : D) (hf : Module.IsUnimodular k (θ.comp (proj i))),
      θ a ≠ 0 ∧ IsClosed (Set.range (orbit (θ.comp (proj i)) hf)) := by
  obtain ⟨⟨g, c, he⟩, -⟩ := unit_smul_translate_and_range_of_counit_mem_range G m a hm ha hpoint
  have ha_span : Submodule.span k (Set.range fun g : P => ρ g a) = ⊤ := by
    rw [he, Units.smul_def]
    exact span_unit_smul_translate ρ m g c hspan
  obtain ⟨b, hb⟩ := Module.isUnimodular_iff.mp ha
  have hb' : Module.IsUnimodular k b :=
    Module.isUnimodular_of_apply_eq_one (f := Module.Dual.eval k M a) hb
  obtain ⟨d, hd, hclosed, -⟩ :=
    exists_isClosed_range_projectiveOrbitMap_subset_closure (H := G) b hb'
  have hd₀ : d ≠ 0 := by
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hd
    intro hz
    rw [hz, map_zero] at hf
    exact zero_ne_one hf
  obtain ⟨t, ht⟩ :=
    exists_apply_ne_zero_of_span (fun g : P => ρ g a) ha_span d hd₀
  let θ : D := ρdual t⁻¹ d
  have hθ : Module.IsUnimodular k θ := unimodular_of_group_action ρdual t⁻¹ hd
  have hn : θ a ≠ 0 := by
    change ρdual t⁻¹ d a ≠ 0
    rw [dual_point_apply, inv_inv]
    exact ht
  have hθclosed : IsClosed (Set.range (orbit θ hθ)) := by
    change IsClosed (Set.range (orbit (ρdual t⁻¹ d) hθ))
    rw [ProjectiveOrbitRightTranslation.range_projectiveOrbitMap_basePointsRepresentation
      (H := G) t⁻¹ d hd]
    exact hclosed
  have hproj_a : proj i a = a := by
    letI : Comodule k (MonoidAlgebra k X) M := Comodule.Corestrict π.toCoalgHom
    exact Comodule.weightProj_of_mem hwa
  have hcomp_i : component θ i⁻¹ = θ.comp (proj i) := by
    rw [components_apply, projection_inv_dual π i θ]
  have hisupp : i⁻¹ ∈ (component θ).support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    apply hn
    rw [hcomp_i] at hz
    have heval := LinearMap.congr_fun hz a
    simpa only [LinearMap.comp_apply, hproj_a, LinearMap.zero_apply] using heval
  have hdual_min (j : X) (hj : j ∈ (component θ).support) (hji : j ≠ i⁻¹) :
      ((σ⁻¹) i⁻¹).toAdd < ((σ⁻¹) j).toAdd := by
    have hcomp_j : component θ j = θ.comp (proj j⁻¹) := by
      rw [components_apply]
      simpa only [inv_inv] using projection_inv_dual π j⁻¹ θ
    have hp : projection (V := M) π.toCoalgHom j⁻¹ ≠ 0 := by
      intro hz
      exact (Finsupp.mem_support_iff.mp hj) (by rw [hcomp_j, hz, LinearMap.comp_zero])
    have hocc : ∃ g : P, j⁻¹ ∈ (component (ρ g m)).support := by
      obtain ⟨g, hg⟩ := exists_apply_ne_zero_of_span (fun g : P => ρ g m) hspan _ hp
      exact ⟨g, Finsupp.mem_support_iff.mpr (by rwa [components_apply])⟩
    have hne : j⁻¹ ≠ i := by
      intro heq
      exact hji (by simpa only [inv_inv] using congrArg Inv.inv heq)
    simpa only [inv_pairing_apply, inv_inv] using hmin j⁻¹ hne hocc
  obtain ⟨j, hj, hjmin, -, ψ, hψ, hlim⟩ :=
    exists_leastSupportedWeight_counitPoint_mem_closure π σ⁻¹ hσdual θ hθ
  have hji : j = i⁻¹ := by
    by_contra hne
    exact (not_lt_of_ge (hdual_min j hj hne).le) (hjmin i⁻¹ hisupp (Ne.symm hne))
  subst j
  have hmem : ∃ hf : Module.IsUnimodular k (component θ i⁻¹),
      orbit (component θ i⁻¹) hf unitPoint ∈ Set.range (orbit θ hθ) :=
    ⟨Module.isUnimodular_of_apply_eq_one (f := ψ) hψ, by rwa [hθclosed.closure_eq] at hlim⟩
  rw [hcomp_i] at hmem
  obtain ⟨hf, hfmem⟩ := hmem
  have hrange := (unit_smul_translate_and_range_of_counit_mem_range
    G θ (θ.comp (proj i)) hθ hf hfmem).2
  exact ⟨θ, hf, hn, hrange.symm ▸ hθclosed⟩

open CyclicOrbitSpan PrimalDualWeightOrbitSpecialization RetainedOrbitLeastWeightLine
  BorelProjectiveFixedPoints

private theorem exists_projected_covector_closedOrbit_of_span
    [_root_.IsReduced G] [IrreducibleSpace (PrimeSpectrum G)] [Algebra.Smooth k G] [CharP k 2]
    (hπ : Function.Surjective π) (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj (HopfIdeal.kerOfSurjective π hπ))
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
    (hBT : B ≤ HopfIdeal.kerOfSurjective π hπ)
    (m : M) (hm : Module.IsUnimodular k m)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (hspan : Submodule.span k (Set.range fun g : P => ρ g m) = ⊤) :
    ∃ (σ : X →* Multiplicative ℤ) (i : X) (a : M) (ha : Module.IsUnimodular k a)
        (x : closedPoints (projectiveOrbitScheme (H := G) m hm))
        (θ : Module.Dual k M) (hf : Module.IsUnimodular k (θ.comp (proj i))),
      Set.InjOn (fun χ => (σ χ).toAdd) (activeWeights (V := M) π.toCoalgHom : Set X) ∧
      a ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom i ∧
      x ∈ fixedClosedPoints G m hm (HopfIdeal.kerOfSurjective π hπ) ∧
      projectiveOrbitι (H := G) m hm x.val = orbit a ha unitPoint ∧
      θ a ≠ 0 ∧ IsClosed (Set.range (orbit (θ.comp (proj i)) hf)) := by
  obtain ⟨σ, hσ, hσdual, -, -⟩ :=
    exists_primal_dual_leastSupportedWeight_specializations G π hπ M hT
  obtain ⟨i, g, ha, x, -, hmin, hwa, hxf, hx, -⟩ :=
    exists_leastOrbitWeight_projection_line G π hπ m hm hG hT B hB hBT hline σ hσ
  let a : M := component (ρ g m) i
  have hpoint : orbit a ha unitPoint ∈ Set.range (orbit m hm) := by
    have hmem : projectiveOrbitι (H := G) m hm x.val ∈ Set.range (orbit m hm) := by
      rw [← range_projectiveOrbitι (H := G) m hm]
      exact ⟨x.val, rfl⟩
    exact hx ▸ hmem
  obtain ⟨θ, hf, hη, hclosed⟩ :=
    exists_projected_covector_closedOrbit G π m a hm ha hspan hpoint σ hσdual i hwa hmin
  exact ⟨σ, i, a, ha, x, θ, hf, hσ, hwa, hxf, hx, hη, hclosed⟩

/-- On the cyclic carrier of the retained line, use one pairing to
choose the primal extremal line and a projected form with closed dual orbit. -/
theorem exists_cyclic_projected_covector_closedOrbit
    [_root_.IsReduced G] [IrreducibleSpace (PrimeSpectrum G)] [Algebra.Smooth k G] [CharP k 2]
    (hπ : Function.Surjective π) (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj (HopfIdeal.kerOfSurjective π hπ))
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
    (hBT : B ≤ HopfIdeal.kerOfSurjective π hπ)
    (m : M) (hm : Module.IsUnimodular k m)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B) :
    ∃ (σ : X →* Multiplicative ℤ) (i : X) (a : cyclicSubcomodule (k := k) (H := G) m)
        (ha : Module.IsUnimodular k a)
        (x : closedPoints (projectiveOrbitScheme (H := G) (cyclicVector (k := k) (H := G) m)
          (cyclicVector_isUnimodular (H := G) m hm)))
        (θ : Module.Dual k (cyclicSubcomodule (k := k) (H := G) m))
        (hf : Module.IsUnimodular k (θ.comp (proj i))),
      Set.InjOn (fun χ => (σ χ).toAdd)
        (activeWeights (V := cyclicSubcomodule (k := k) (H := G) m) π.toCoalgHom : Set X) ∧
      a ∈ DiagonalizableGroup.weightSpace (cyclicSubcomodule (k := k) (H := G) m)
        π.toCoalgHom i ∧
      x ∈ fixedClosedPoints G (cyclicVector (k := k) (H := G) m)
        (cyclicVector_isUnimodular (H := G) m hm) (HopfIdeal.kerOfSurjective π hπ) ∧
      projectiveOrbitι (H := G) (cyclicVector (k := k) (H := G) m)
        (cyclicVector_isUnimodular (H := G) m hm) x.val = orbit a ha unitPoint ∧
      θ a ≠ 0 ∧ IsClosed (Set.range (orbit (θ.comp (proj i)) hf)) := by
  have hWline : (k ∙ (cyclicVector (k := k) (H := G) m)).stabilizerHopfIdeal G = B :=
    (cyclicVector_stabilizer (H := G) m).trans hline
  have hWspan : Submodule.span k (Set.range fun g : P =>
      basePointsRepresentation (R := k) (H := G) (cyclicSubcomodule (k := k) (H := G) m) g
        (cyclicVector (k := k) (H := G) m)) = ⊤ :=
    cyclicVector_spans (H := G) m
  exact exists_projected_covector_closedOrbit_of_span G π hπ hG hT B hB hBT
    (cyclicVector (k := k) (H := G) m) (cyclicVector_isUnimodular (H := G) m hm) hWline hWspan

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CyclicClosedDualOrbit
