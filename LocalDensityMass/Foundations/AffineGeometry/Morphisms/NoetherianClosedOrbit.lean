import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.NoetherianSpace

/-! Closed-orbit extraction by descending closed subsets.

This is a topological comparison for the orbit-boundary argument in Milne 1.66.
An application to schemes must separately identify the point space and prove
local closedness of its orbits. An orbit of rational points on all scheme points
is not automatically a geometric orbit.
-/
noncomputable section
open Set TopologicalSpace
namespace LocalDensityMass.NoetherianClosedOrbit
variable {Y : Type*} [TopologicalSpace Y]

/-- A locally closed subset has a closed boundary in its closure. -/
theorem boundary_isClosed {s : Set Y} (h : IsLocallyClosed s) :
    IsClosed (closure s \ s) :=
  isOpen_compl_iff.mp h.isOpen_coborder

/-- Empty boundary is exactly closedness, including the empty subset. -/
theorem boundary_eq_empty_iff (s : Set Y) :
    closure s \ s = ∅ ↔ IsClosed s := by
  rw [sdiff_eq_empty]
  exact closure_subset_iff_isClosed

/-- A genuine homeomorphism preserving a subset preserves its whole closure. -/
theorem closure_preimage (e : Y ≃ₜ Y) (s : Set Y) (h : e ⁻¹' s = s) :
    e ⁻¹' closure s = closure s := by
  rw [e.preimage_closure, h]

/-- Both inverse translations are retained through the whole boundary. -/
theorem boundary_preimage (e : Y ≃ₜ Y) (s : Set Y) (h : e ⁻¹' s = s) :
    e ⁻¹' (closure s \ s) = closure s \ s := by
  rw [preimage_sdiff, closure_preimage e s h, h]

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- Each translation preserves the whole orbit closure. -/
theorem closure_stable (x : X) (g : G) :
    MapsTo (g • ·) (closure (MulAction.orbit G x)) (closure (MulAction.orbit G x)) := by
  intro y hy
  exact smul_closure_orbit_subset g x (mem_image_of_mem _ hy)

/-- Both the closure and its orbit have inverse translations, so the boundary
is invariant as a whole subset. -/
theorem boundary_stable (x : X) (g : G) :
    MapsTo (g • ·) (closure (MulAction.orbit G x) \ MulAction.orbit G x)
      (closure (MulAction.orbit G x) \ MulAction.orbit G x) := by
  rintro y ⟨hy, hn⟩
  refine ⟨closure_stable x g hy, fun h => hn ?_⟩
  have hi := MulAction.mem_orbit_of_mem_orbit g⁻¹ h
  simpa only [inv_smul_smul] using hi

omit [ContinuousConstSMul G X] in
/-- Local closedness supplies the closed boundary. -/
theorem boundary_closed (x : X) (h : IsLocallyClosed (MulAction.orbit G x)) :
    IsClosed (closure (MulAction.orbit G x) \ MulAction.orbit G x) := by
  exact boundary_isClosed h

/-- A locally closed orbit whose closure is minimal among the orbit closures
through its closure is closed. No dimension or Noetherian premise is needed. -/
theorem closed_of_minimal_closure (x : X)
    (hl : IsLocallyClosed (MulAction.orbit G x))
    (hm : ∀ y ∈ closure (MulAction.orbit G x),
      closure (MulAction.orbit G x) ⊆ closure (MulAction.orbit G y)) :
    IsClosed (MulAction.orbit G x) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  by_contra hn
  let B := closure (MulAction.orbit G x) \ MulAction.orbit G x
  have ho : MulAction.orbit G y ⊆ B := by
    rintro z ⟨g, rfl⟩
    exact boundary_stable x g ⟨hy, hn⟩
  have hc : closure (MulAction.orbit G y) ⊆ B :=
    closure_minimal ho (boundary_closed x hl)
  have hx := hc (hm y hy (subset_closure (MulAction.mem_orbit_self x)))
  exact hx.2 (MulAction.mem_orbit_self x)

/-- Noetherian descent extracts a closed orbit inside any nonempty closed
invariant set, provided its point orbits are locally closed. -/
theorem exists_closed_orbit_in [NoetherianSpace X] (Z : Set X)
    (hZ : IsClosed Z) (hne : Z.Nonempty)
    (hst : ∀ g : G, MapsTo (g • ·) Z Z)
    (hl : ∀ x ∈ Z, IsLocallyClosed (MulAction.orbit G x)) :
    ∃ x ∈ Z, IsClosed (MulAction.orbit G x) := by
  let P : Closeds X → Prop := fun C =>
    ∃ x ∈ Z, (C : Set X) = closure (MulAction.orbit G x)
  obtain ⟨x₀, hx₀⟩ := hne
  have hp : {C | P C}.Nonempty :=
    ⟨⟨closure (MulAction.orbit G x₀), isClosed_closure⟩, x₀, hx₀, rfl⟩
  obtain ⟨C, hC, hmin⟩ := WellFoundedLT.exists_minimal
    (inferInstance : WellFoundedLT (Closeds X)) {C | P C} hp
  obtain ⟨x, hx, hCx⟩ := hC
  refine ⟨x, hx, closed_of_minimal_closure x (hl x hx) ?_⟩
  intro y hy
  have ho : MulAction.orbit G x ⊆ Z := by
    rintro z ⟨g, rfl⟩
    exact hst g hx
  have hyZ : y ∈ Z := closure_minimal ho hZ hy
  have hsub : closure (MulAction.orbit G y) ⊆ closure (MulAction.orbit G x) := by
    apply closure_minimal _ isClosed_closure
    rintro z ⟨g, rfl⟩
    exact closure_stable x g hy
  let D : Closeds X := ⟨closure (MulAction.orbit G y), isClosed_closure⟩
  have hD : P D := ⟨y, hyZ, rfl⟩
  have hDC : D ≤ C := by
    change closure (MulAction.orbit G y) ⊆ (C : Set X)
    rwa [hCx]
  have hCD : C ≤ D := hmin hD hDC
  change (C : Set X) ⊆ closure (MulAction.orbit G y) at hCD
  rwa [hCx] at hCD

/-- The ambient nonempty case, without a supplied invariant subset. -/
theorem exists_closed_orbit [NoetherianSpace X] [Nonempty X]
    (hl : ∀ x : X, IsLocallyClosed (MulAction.orbit G x)) :
    ∃ x : X, IsClosed (MulAction.orbit G x) := by
  obtain ⟨x, _, hx⟩ := exists_closed_orbit_in (G := G) (univ : Set X)
    isClosed_univ Set.univ_nonempty (fun _ _ _ => trivial) (fun x _ => hl x)
  exact ⟨x, hx⟩

end LocalDensityMass.NoetherianClosedOrbit
