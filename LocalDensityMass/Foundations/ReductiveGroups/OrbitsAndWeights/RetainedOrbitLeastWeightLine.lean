import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.FiniteOrbitCentrality
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.RetainedOrbitWeightSpecialization
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The least weight across the retained rational orbit has one projected line. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Comodule WithConv
open scoped BigOperators

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedOrbitLeastWeightLine

private theorem exists_least_orbit_weight {P X V : Type*} [AddCommMonoid V]
    (d : P → X →₀ V) (s : Finset X) (ord : X → ℤ)
    (hs : ∀ g, (d g).support ⊆ s) (hinj : Set.InjOn ord (s : Set X))
    (h : ∃ g, (d g).support.Nonempty) :
    ∃ i g, i ∈ (d g).support ∧
      ∀ j, j ≠ i → (∃ t, j ∈ (d t).support) → ord i < ord j := by
  classical
  let w := s.filter fun i => ∃ g, i ∈ (d g).support
  have hw : w.Nonempty := by
    obtain ⟨g, i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨hs g hi, g, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image w ord hw
  obtain ⟨his, g, hig⟩ := Finset.mem_filter.mp hi
  refine ⟨i, g, hig, ?_⟩
  rintro j hne ⟨t, hjt⟩
  exact lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr ⟨hs t hjt, t, hjt⟩))
    (fun he => hne (hinj his (hs t hjt) he).symm)

private theorem exists_containing_submodule {k R M P I : Type*}
    [Field k] [CommRing R] [IsDomain R] [Algebra k R] [AddCommGroup M] [Module k M]
    [Fintype I] (v : P → M) (L : I → Submodule k M)
    (point : P → R →ₐ[k] k) (coefficient : Module.Dual k M → R)
    (heval : ∀ g φ, point g (coefficient φ) = φ (v g))
    (hsep : ∀ r, (∀ g, point g r = 0) → r = 0)
    (hcover : ∀ g, ∃ i, v g ∈ L i) :
    ∃ i, ∀ g, v g ∈ L i := by
  classical
  by_contra h
  push Not at h
  choose g hg using h
  have hw (i : I) : ∃ φ : Module.Dual k M,
      (∀ x ∈ L i, φ x = 0) ∧ φ (v (g i)) ≠ 0 := by
    have hq : (L i).mkQ (v (g i)) ≠ 0 := fun hz =>
      hg i ((Submodule.Quotient.mk_eq_zero (L i)).mp hz)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k (M ⧸ L i),
        ψ ((L i).mkQ (v (g i))) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp hn)
    refine ⟨ψ.comp (L i).mkQ, ?_, hψ⟩
    intro x hx
    change ψ ((L i).mkQ x) = 0
    have hz : (L i).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (L i)).mpr hx
    rw [hz, map_zero]
  choose φ hφ hφg using hw
  have hn (i : I) : coefficient (φ i) ≠ 0 := by
    intro hz
    exact hφg i (by rw [← heval, hz, map_zero])
  have hprod : (∏ i, coefficient (φ i)) = 0 := by
    apply hsep
    intro t
    obtain ⟨i, hi⟩ := hcover t
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [heval]; exact hφ i _ hi)
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => hn i) hprod

private theorem span_eq_of_mem_singleton {k M : Type*} [Field k] [AddCommGroup M]
    [Module k M] [Module.Finite k M] {a b : M} (ha : a ≠ 0) (h : a ∈ k ∙ b) :
    k ∙ a = k ∙ b := by
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, Submodule.span_zero_singleton, Submodule.mem_bot] at h
    exact ha h
  apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
  rw [finrank_span_singleton ha, finrank_span_singleton hb]

open BorelProjectiveFixedPoints ExtremalWeightComponents RetainedOrbitWeightSpecialization

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  [IrreducibleSpace (PrimeSpectrum G)] [Algebra.Smooth k G] {X : Type u} [CommGroup X]
  (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "P" => WithConv (G →ₐ[k] k)
local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "Y" => projectiveOrbitScheme (H := G) m hm
local notation "orbitι" => projectiveOrbitι (H := G) m hm
local notation "ρ" => basePointsRepresentation (H := G) M
local notation "component" => components (BialgHom.toCoalgHom π)
local notation "unitPoint" => AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)

/-- Select the least weight that occurs on the retained rational orbit. The
chosen nonzero projection represents a fixed point, and all projections at
that weight belong to its line. -/
theorem exists_leastOrbitWeight_projection_line [CharP k 2]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (σ : X →* Multiplicative ℤ)
    (hσ : Set.InjOn (fun χ => (σ χ).toAdd) (activeWeights (V := M) π.toCoalgHom : Set X)) :
    ∃ (i : X) (g₀ : P) (ha : Module.IsUnimodular k (component (ρ g₀ m) i))
        (x : closedPoints Y),
      i ∈ (component (ρ g₀ m)).support ∧
      (∀ j, j ≠ i → (∃ g : P, j ∈ (component (ρ g m)).support) → (σ i).toAdd < (σ j).toAdd) ∧
      component (ρ g₀ m) i ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom i ∧
      x ∈ fixedClosedPoints G m hm T ∧
      orbitι x.val = projectiveOrbitMap (H := G) (component (ρ g₀ m) i) ha unitPoint ∧
      ∀ g : P, component (ρ g m) i ∈ k ∙ component (ρ g₀ m) i := by
  classical
  let d (g : P) := component (ρ g m)
  have hnonempty : ∃ g, (d g).support.Nonempty := by
    obtain ⟨j, hj, -⟩ := exists_fixedPoint_of_leastSupportedWeight G π hπ m hm B hB hline σ hσ 1
    exact ⟨1, j, hj⟩
  obtain ⟨i, g₀, hi, hmin⟩ :=
    exists_least_orbit_weight d _ (fun χ => (σ χ).toAdd)
      (fun g => support_subset_activeWeights π.toCoalgHom (ρ g m)) hσ hnonempty
  have hfixed (g : P) (hg : i ∈ (d g).support) :
      ∃ (hw : Module.IsUnimodular k (d g i)) (x : closedPoints Y),
        x ∈ fixedClosedPoints G m hm T ∧
        orbitι x.val = projectiveOrbitMap (H := G) (d g i) hw unitPoint := by
    obtain ⟨j, hj, hjmin, hw, x, hxf, hx⟩ :=
      exists_fixedPoint_of_leastSupportedWeight G π hπ m hm B hB hline σ hσ g
    have hji : j = i := by
      by_contra hne
      exact (not_lt_of_ge (hmin j hne ⟨g, hj⟩).le) (hjmin i hg (Ne.symm hne))
    subst j
    exact ⟨hw, x, hxf, hx⟩
  obtain ⟨ha, x, hxf, hx⟩ := hfixed g₀ hi
  have hfinite := finite_fixedClosedPoints G π hπ m hm hG hT B hline ⟨hB, hBT⟩
  let F := ↥(fixedClosedPoints G m hm T)
  letI : Fintype F := hfinite.fintype
  have hrep (y : F) : ∃ g : P, orbitPoint G m hm g = y.val.val := by
    exact (Set.ext_iff.mp (range_orbitPoint G m hm) y.val.val).mpr y.val.property
  let rep (y : F) : P := Classical.choose (hrep y)
  let L (y : F) : Submodule k M := k ∙ ρ (rep y) m
  have hid : (1 : P).ofConv = Bialgebra.counitAlgHom k G := by
    simp only [AlgHom.convOne_def, ofConv_toConv, Algebra.ofId_self, AlgHom.id_comp]
  have hcover (g : P) : ∃ y : F, d g i ∈ L y := by
    by_cases hg : i ∈ (d g).support
    · obtain ⟨hw, y, hyf, hy⟩ := hfixed g hg
      let z : F := ⟨y, hyf⟩
      have hz : orbitPoint G m hm (rep z) = y.val := Classical.choose_spec (hrep z)
      rw [← hz] at hy
      have hcomp := congrArg (fun f : Spec (.of G) ⟶ _ => f (AlgHom.kernelPoint (rep z).ofConv))
        (toProjectiveOrbit_projectiveOrbitι (H := G) m hm)
      simp only [Scheme.Hom.comp_apply] at hcomp
      change orbitι (orbitPoint G m hm (rep z)) =
        projectiveOrbitMap (H := G) m hm (AlgHom.kernelPoint (rep z).ofConv) at hcomp
      rw [hcomp, ← hid] at hy
      have heq := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq m hm (d g i) hw (rep z) 1).mp hy
      rw [map_one, Module.End.one_apply] at heq
      refine ⟨z, ?_⟩
      change d g i ∈ k ∙ ρ (rep z) m
      rw [heq]
      exact Submodule.mem_span_singleton_self _
    · have hzero : d g i = 0 := Finsupp.notMem_support_iff.mp hg
      exact ⟨⟨x, hxf⟩, hzero.symm ▸ Submodule.zero_mem _⟩
  letI : IsDomain G := FiniteOrbitCentrality.domain_of_reduced_irreducible
  let coeff (φ : Module.Dual k M) : G :=
    matrixCoefficient (C := G) (φ.comp (projection π.toCoalgHom i)) m
  have heval (g : P) (φ : Module.Dual k M) : g.ofConv (coeff φ) = φ (d g i) := by
    rw [show d g i = projection π.toCoalgHom i (ρ g m) from components_apply _ _ _]
    exact Comodule.apply_matrixCoefficient g (φ.comp (projection π.toCoalgHom i)) m
  have hsep (r : G) (hr : ∀ g : P, g.ofConv r = 0) : r = 0 := by
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
    intro g
    rw [map_zero]
    exact hr (toConv g)
  obtain ⟨y, hy⟩ := exists_containing_submodule
    (fun g => d g i) L (fun g : P => g.ofConv) coeff heval hsep hcover
  have heq : k ∙ d g₀ i = L y :=
    span_eq_of_mem_singleton (Finsupp.mem_support_iff.mp hi) (hy g₀)
  refine ⟨i, g₀, ha, x, hi, hmin, ?_, hxf, hx, ?_⟩
  · rw [components_apply]
    exact projection_mem_weightSpace π.toCoalgHom (ρ g₀ m) i
  · intro g
    rw [show component (ρ g₀ m) i = d g₀ i from rfl, heq]
    exact hy g

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedOrbitLeastWeightLine
