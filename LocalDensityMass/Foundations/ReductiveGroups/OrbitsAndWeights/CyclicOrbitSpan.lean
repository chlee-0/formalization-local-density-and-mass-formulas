import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
import TauCeti.LinearAlgebra.Unimodular

/-! # The cyclic representation of a retained orbit vector

The rational orbit span is a subcomodule for reduced finite-type groups over
an algebraically closed field. In the inherited representation, the lifts of
the rational translates span the whole carrier. The matrix-coefficient
criterion identifies the whole stabilizer ideal of the lifted line with the
one. The comparison of stabilizer ideals applies to any injective
comodule morphism over a field.
-/

noncomputable section

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CyclicOrbitSpan

section Linear

variable {k M V : Type*} [Field k]
  [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]

/-- Quotient functionals pull back along the inclusion of a subspace and its image. -/
theorem quotientDual_pullback (f : M →ₗ[k] V) (L : Submodule k M)
    (φ : Module.Dual k (V ⧸ L.map f)) :
    ∃ ψ : Module.Dual k (M ⧸ L),
      ψ.comp L.mkQ = (φ.comp (L.map f).mkQ).comp f := by
  let q := (φ.comp (L.map f).mkQ).comp f
  have hq : L ≤ LinearMap.ker q := by
    intro x hx
    have he : (L.map f).mkQ (f x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem hx)
    rw [LinearMap.mem_ker]
    change φ ((L.map f).mkQ (f x)) = 0
    rw [he, map_zero]
  exact ⟨L.liftQ q hq, Submodule.liftQ_mkQ L q hq⟩

/-- Every quotient functional extends along an injective linear map and the image subspace. -/
theorem quotientDual_extension (f : M →ₗ[k] V) (hf : Function.Injective f)
    (L : Submodule k M) (ψ : Module.Dual k (M ⧸ L)) :
    ∃ φ : Module.Dual k (V ⧸ L.map f),
      (φ.comp (L.map f).mkQ).comp f = ψ.comp L.mkQ := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective hf)
  let q := (ψ.comp L.mkQ).comp r
  have hq : L.map f ≤ LinearMap.ker q := by
    rintro _ ⟨x, hx, rfl⟩
    have he : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [LinearMap.mem_ker]
    change ψ (L.mkQ ((r.comp f) x)) = 0
    rw [hr, LinearMap.id_apply, he, map_zero]
  refine ⟨(L.map f).liftQ q hq, ?_⟩
  rw [Submodule.liftQ_mkQ, LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- The linear span of a monoid orbit is stable under that monoid. -/
theorem orbit_span_mem {P : Type*} [Monoid P]
    (ρ : P →* Module.End k M) (m : M) (g : P) {x : M}
    (hx : x ∈ Submodule.span k (Set.range fun h : P ↦ ρ h m)) :
    ρ g x ∈ Submodule.span k (Set.range fun h : P ↦ ρ h m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨g * h, ?_⟩
    change ρ (g * h) m = ρ g (ρ h m)
    rw [map_mul]
    rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- If the included family spans the image of an injection, it spans the source. -/
theorem span_eq_top_of_ambient_span {S : Type*} (f : M →ₗ[k] V)
    (hf : Function.Injective f) (v : S → M)
    (h : Submodule.span k (Set.range fun s ↦ f (v s)) = LinearMap.range f) :
    Submodule.span k (Set.range v) = ⊤ := by
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp]
  exact h

end Linear

open TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

section Naturality

variable {k H M V : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]
  [AddCommGroup V] [Module k V] [Comodule k H V]

/-- A comodule morphism intertwines the two actions of the same rational point. -/
theorem map_basePointsRepresentation (f : Comodule.Hom k H M V)
    (g : WithConv (H →ₐ[k] k)) (m : M) :
    f (basePointsRepresentation M g m) = basePointsRepresentation V g (f m) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  rw [map_sub, sub_eq_zero]
  have h := congrArg g.ofConv (Comodule.matrixCoefficient_map f φ m)
  simpa only [Comodule.apply_matrixCoefficient, LinearMap.comp_apply,
    Comodule.Hom.coe_toLinearMap] using h.symm

/-- The stabilizer Hopf ideal agrees with that of the image under an injection. -/
theorem stabilizerHopfIdeal_map_eq (f : Comodule.Hom k H M V)
    (hf : Function.Injective f.toLinearMap) (L : Submodule k M) :
    (L.map f.toLinearMap).stabilizerHopfIdeal H = L.stabilizerHopfIdeal H := by
  apply le_antisymm
  · apply (Submodule.stabilizerHopfIdeal_le_iff _ _).mpr
    intro φ z hz
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨ψ, hψ⟩ := quotientDual_pullback f.toLinearMap L φ
    change matrixCoefficient (C := H) (φ.comp (L.map f.toLinearMap).mkQ) (f w) ∈
      L.stabilizerHopfIdeal H
    rw [Comodule.matrixCoefficient_map f, ← hψ]
    exact Submodule.matrixCoefficient_mem_stabilizerHopfIdeal L ψ hw
  · apply (Submodule.stabilizerHopfIdeal_le_iff _ _).mpr
    intro ψ w hw
    obtain ⟨φ, hφ⟩ := quotientDual_extension f.toLinearMap hf L ψ
    rw [← hφ, ← Comodule.matrixCoefficient_map f]
    exact Submodule.matrixCoefficient_mem_stabilizerHopfIdeal _ φ (Submodule.mem_map_of_mem hw)

end Naturality

section Cyclic

variable {k H M : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- The rational translates of the vector generate this span. -/
def rationalOrbitSpan (m : M) : Submodule k M :=
  Submodule.span k (Set.range fun g : WithConv (H →ₐ[k] k) ↦ basePointsRepresentation M g m)

/-- The counit translate is the vector. -/
theorem mem_rationalOrbitSpan (m : M) : m ∈ rationalOrbitSpan (k := k) (H := H) m := by
  exact Submodule.subset_span ⟨1, by simp⟩

variable [IsAlgClosed k] [Algebra.FiniteType k H] [_root_.IsReduced H]

/-- Point separation gives the inherited subcomodule on the rational orbit span. -/
def cyclicSubcomodule (m : M) : Subcomodule k H M :=
  Subcomodule.ofEndOfPointStable (K := k) (rationalOrbitSpan (k := k) (H := H) m)
    (fun g x hx ↦ by
      have h : basePointsRepresentation M (toConv g) x ∈ rationalOrbitSpan (k := k) (H := H) m :=
        orbit_span_mem (basePointsRepresentation (H := H) M) m (toConv g) hx
      have hact := endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation (toConv g) x
      rw [ofConv_toConv] at hact
      rw [endOfPoint_tmul, one_smul, hact]
      exact Submodule.tmul_mem_baseChange_of_mem (1 : k) h)

/-- The cyclic subcomodule has the prescribed underlying span. -/
theorem cyclicSubcomodule_toSubmodule (m : M) :
    (cyclicSubcomodule (k := k) (H := H) m).toSubmodule = rationalOrbitSpan (k := k) (H := H) m :=
  Subcomodule.ofEndOfPointStable_toSubmodule (K := k) _ _

/-- The carrier is finite when the representation is finite. -/
theorem cyclicSubcomodule_finite [Module.Finite k M] (m : M) :
    Module.Finite k (cyclicSubcomodule (k := k) (H := H) m) :=
  (cyclicSubcomodule (k := k) (H := H) m).finite

/-- The lift of the retained vector. -/
def cyclicVector (m : M) : cyclicSubcomodule (k := k) (H := H) m :=
  ⟨m, by
    change m ∈ (cyclicSubcomodule (k := k) (H := H) m).toSubmodule
    rw [cyclicSubcomodule_toSubmodule]
    exact mem_rationalOrbitSpan (k := k) (H := H) m⟩

@[simp]
theorem cyclicVector_coe (m : M) :
    (cyclicVector (k := k) (H := H) m : M) = m :=
  rfl

/-- Restricting a selecting functional gives unimodularity of the lifted vector. -/
theorem cyclicVector_isUnimodular (m : M) (hm : Module.IsUnimodular k m) :
    Module.IsUnimodular k (cyclicVector (k := k) (H := H) m) := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hm
  refine Module.isUnimodular_iff.mpr
    ⟨φ.comp (cyclicSubcomodule (k := k) (H := H) m).subtype.toLinearMap, ?_⟩
  simpa only [LinearMap.comp_apply, Comodule.Hom.coe_toLinearMap,
    Subcomodule.subtype_apply, cyclicVector_coe] using hφ

private theorem subtype_toLinearMap_injective (N : Subcomodule k H M) :
    Function.Injective N.subtype.toLinearMap := by
  intro x y h
  apply Subtype.ext
  simpa only [Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply] using h

/-- Rational translates of the lifted vector span the entire cyclic carrier. -/
theorem cyclicVector_spans (m : M) :
    Submodule.span k (Set.range fun g : WithConv (H →ₐ[k] k) ↦
      basePointsRepresentation (cyclicSubcomodule (k := k) (H := H) m) g
        (cyclicVector (k := k) (H := H) m)) = ⊤ := by
  let N := cyclicSubcomodule (k := k) (H := H) m
  let u : N := cyclicVector (k := k) (H := H) m
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  let f := N.subtype
  change Submodule.span k
    (Set.range fun g : WithConv (H →ₐ[k] k) ↦ basePointsRepresentation N g u) = ⊤
  apply span_eq_top_of_ambient_span f.toLinearMap (subtype_toLinearMap_injective N)
  have hfamily : (fun g : WithConv (H →ₐ[k] k) ↦
      f.toLinearMap (basePointsRepresentation N g u)) =
      (fun g ↦ basePointsRepresentation M g m) := by
    funext g
    have hfu : f u = m := by
      simp only [f, Subcomodule.subtype_apply, u, cyclicVector_coe]
    simpa only [Comodule.Hom.coe_toLinearMap, hfu] using
      map_basePointsRepresentation f g u
  rw [hfamily]
  change rationalOrbitSpan (k := k) (H := H) m = LinearMap.range f.toLinearMap
  rw [← cyclicSubcomodule_toSubmodule]
  change N.toSubmodule = LinearMap.range f.toLinearMap
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, by simp only [f, Comodule.Hom.coe_toLinearMap,
      Subcomodule.subtype_apply]⟩
  · rintro ⟨y, rfl⟩
    simpa only [f, Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply,
      Subcomodule.mem_toSubmodule] using y.property

/-- The lifted line has the same whole stabilizer ideal as the retained line. -/
theorem cyclicVector_stabilizer (m : M) :
    let _ : AddCommGroup (cyclicSubcomodule (k := k) (H := H) m) := Module.addCommMonoidToAddCommGroup k
    (k ∙ cyclicVector (k := k) (H := H) m).stabilizerHopfIdeal H =
      (k ∙ m).stabilizerHopfIdeal H := by
  let N := cyclicSubcomodule (k := k) (H := H) m
  let u : N := cyclicVector (k := k) (H := H) m
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  let f := N.subtype
  change (k ∙ u).stabilizerHopfIdeal H = (k ∙ m).stabilizerHopfIdeal H
  have h := stabilizerHopfIdeal_map_eq f (subtype_toLinearMap_injective N) (k ∙ u)
  have hline : (k ∙ u).map f.toLinearMap = k ∙ m := by
    simp only [Submodule.map_span, Set.image_singleton, f, Comodule.Hom.coe_toLinearMap,
      Subcomodule.subtype_apply, u, cyclicVector_coe]
  rw [hline] at h
  exact h.symm

end Cyclic

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CyclicOrbitSpan
