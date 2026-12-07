import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.AdditiveTorsorSection
import LocalDensityMass.Foundations.FlatDescent.FaithfulTensorEqualizer

/-! # A coordinate from a natural additive difference (background for Milne 17.61)

Let `S` be an `R'`-algebra. An `AdditiveDifference R' S` is a family `diff A g g' ∈ A` on pairs of
`A`-points `g g' : S →ₐ[R'] A`, for every `R'`-algebra `A : Type u` (receiving algebras may be
nonreduced), natural in `A` and additive along chains: `diff g g'' = diff g g' + diff g' g''`.
No group, torsor surjectivity, trivialization or section is assumed.

* `univDiff = diff includeLeft includeRight ∈ S ⊗[R'] S`, and `diff_eq_lift`: every value is the
 image of `univDiff` under `lift g g'`.
* `differential_univDiff`: `AdditiveDescentCocycle.differential` kills `univDiff` (the three
 faces of the right-associated triple tensor).
* With `Module.FaithfullyFlat R' S`: `exists_coordinate` (`cocycle_is_coboundary`) gives
 `s : S` with `diff g g' = g' s - g s` for every `A`, `g`, `g'`; `coordinate` is one such choice.
 `coordinate_unique`: any two coordinates differ by `algebraMap R' S c` for some `c : R'`
 (degree-zero FF equalizer); conversely `coordinate_add_algebraMap` (no FF). Also `diff_self`,
 `diff_swap` and `coordinate_points_unique` (no FF).

Intended use: `R' = k[X]`, `S = Γ(E)` for a stage `E → D(X)` with kernel `N ⊆ Ga`,
`diff e e' = j(e⁻¹e')`. -/

open scoped TensorProduct
open Algebra.TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u

variable (R' S : Type u) [CommRing R'] [CommRing S] [Algebra R' S]

/-- A natural difference on pairs of points of `S` over `R'`, additive along chains. -/
structure AdditiveDifference where
  /-- The difference of two `A`-points. -/
  diff : ∀ (A : Type u) [CommRing A] [Algebra R' A], (S →ₐ[R'] A) → (S →ₐ[R'] A) → A
  diff_comp : ∀ (A B : Type u) [CommRing A] [Algebra R' A] [CommRing B] [Algebra R' B]
    (f : A →ₐ[R'] B) (g g' : S →ₐ[R'] A), f (diff A g g') = diff B (f.comp g) (f.comp g')
  diff_add : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' g'' : S →ₐ[R'] A),
    diff A g g'' = diff A g g' + diff A g' g''

namespace AdditiveDifference

variable {R' S}
variable (P : AdditiveDifference R' S)

/-- The universal difference at the two tensor inclusions. -/
def univDiff : S ⊗[R'] S := P.diff (S ⊗[R'] S) includeLeft includeRight

/-- Every difference is the image of the universal one. -/
theorem diff_eq_lift (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A) :
    P.diff A g g' = lift g g' (fun _ _ => Commute.all _ _) P.univDiff := by
  have h := P.diff_comp (S ⊗[R'] S) A (lift g g' (fun _ _ => Commute.all _ _))
    includeLeft includeRight
  have hl : (lift g g' (fun _ _ => Commute.all _ _)).comp
      (includeLeft : S →ₐ[R'] S ⊗[R'] S) = g := by ext s; simp
  have hr : (lift g g' (fun _ _ => Commute.all _ _)).comp
      (includeRight : S →ₐ[R'] S ⊗[R'] S) = g' := by ext s; simp
  rw [hl, hr] at h
  rw [univDiff, h]

/-- The difference of a point with itself vanishes. -/
theorem diff_self (A : Type u) [CommRing A] [Algebra R' A] (g : S →ₐ[R'] A) :
    P.diff A g g = 0 := by
  have h := P.diff_add A g g g
  linear_combination -h

/-- Differences are antisymmetric. -/
theorem diff_swap (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A) :
    P.diff A g' g = -P.diff A g g' := by
  have h := P.diff_add A g g' g
  rw [P.diff_self] at h
  linear_combination -h

/-- A face of the universal difference is the difference of the two insertions. -/
theorem face_univDiff (q r : S →ₐ[R'] S ⊗[R'] (S ⊗[R'] S)) :
    AdditiveTorsorAction.face q r P.univDiff = P.diff (S ⊗[R'] (S ⊗[R'] S)) q r :=
  (P.diff_eq_lift _ q r).symm

/-- `δ₁₃ = δ₁₂ + δ₂₃` at the universal triple. -/
theorem univDiff_add :
    AdditiveTorsorAction.face AdditiveTorsorAction.ins₁ AdditiveTorsorAction.ins₃ P.univDiff =
      AdditiveTorsorAction.face AdditiveTorsorAction.ins₁ AdditiveTorsorAction.ins₂ P.univDiff +
        AdditiveTorsorAction.face AdditiveTorsorAction.ins₂ AdditiveTorsorAction.ins₃
          P.univDiff := by
  rw [face_univDiff, face_univDiff, face_univDiff]
  exact P.diff_add _ _ _ _

/-- **The descent cocycle condition** for the universal difference. -/
theorem differential_univDiff :
    LocalDensityMass.AdditiveDescentCocycle.differential R' S P.univDiff = 0 := by
  rw [AdditiveTorsorAction.differential_eq_faces, P.univDiff_add]
  abel

section Coordinate

variable [Module.FaithfullyFlat R' S]

/-- **A coordinate for the difference** (faithfully flat descent of the additive cocycle). -/
theorem exists_coordinate :
    ∃ s : S, ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A),
      P.diff A g g' = g' s - g s := by
  obtain ⟨s, hs⟩ :=
    LocalDensityMass.AdditiveDescentCocycle.cocycle_is_coboundary R' S P.univDiff
      P.differential_univDiff
  refine ⟨s, fun A _ _ g g' => ?_⟩
  rw [P.diff_eq_lift, hs, map_sub, lift_tmul, lift_tmul, map_one, map_one, one_mul, mul_one]

/-- One chosen coordinate. -/
noncomputable def coordinate : S := Classical.choose P.exists_coordinate

theorem coordinate_spec (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A) :
    P.diff A g g' = g' P.coordinate - g P.coordinate :=
  Classical.choose_spec P.exists_coordinate A g g'

/-- **Uniqueness modulo the base.** Two coordinates of the same difference differ by the image of
an element of `R'` (equal universal differences and the degree-zero faithfully flat equalizer). -/
theorem coordinate_unique (s t : S)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A),
      P.diff A g g' = g' s - g s)
    (ht : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A),
      P.diff A g g' = g' t - g t) :
    ∃ c : R', t = s + algebraMap R' S c := by
  have h := (hs (S ⊗[R'] S) includeLeft includeRight).symm.trans
    (ht (S ⊗[R'] S) includeLeft includeRight)
  simp only [includeLeft_apply, includeRight_apply] at h
  have hx : (t - s) ⊗ₜ[R'] (1 : S) = (1 : S) ⊗ₜ[R'] (t - s) := by
    rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    linear_combination h
  obtain ⟨c, hc⟩ := LocalDensityMass.FaithfulAffineEqualizer.exists_preimage (C := R') (t - s) hx
  exact ⟨c, by rw [hc]; ring⟩

end Coordinate

/-- Adding the image of a base element to a coordinate gives a coordinate (no faithful flatness). -/
theorem coordinate_add_algebraMap (s : S)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A),
      P.diff A g g' = g' s - g s) (c : R')
    (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A) :
    P.diff A g g' = g' (s + algebraMap R' S c) - g (s + algebraMap R' S c) := by
  rw [hs, map_add, map_add, AlgHom.commutes, AlgHom.commutes]
  ring

/-- Two coordinates of the same difference differ by a function with equal values at any two
points (no faithful flatness needed). -/
theorem coordinate_points_unique (s t : S)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A),
      P.diff A g g' = g' s - g s)
    (ht : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A),
      P.diff A g g' = g' t - g t)
    (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A) :
    g (s - t) = g' (s - t) := by
  have h := (hs A g g').symm.trans (ht A g g')
  rw [map_sub, map_sub]
  linear_combination -h

end AdditiveDifference

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
