import LocalDensityMass.LocalDensity.Odd.GramTransverseProductDeterminant
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Banach

/-! An identity chart on the diagonal Gram fibre, with its strictly
lower matrix entries as parameters. -/

noncomputable section

open scoped Matrix.Norms.Elementwise
open Filter Topology LocalDensity.GramMapDifferential

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "P" => (Fin n → Fin n → K)
local notation "L" => Lower n → K
local notation "V" => Upper n → K

private def entryProjection (a b : Fin n) : M →L[K] K :=
  (ContinuousLinearMap.proj b : (Fin n → K) →L[K] K).comp
    (ContinuousLinearMap.proj a : (Fin n → Fin n → K) →L[K] (Fin n → K))

private def lowerProjection : M →L[K] L :=
  ContinuousLinearMap.pi (fun p => entryProjection p.val.1 p.val.2)

private def upperProjection : M →L[K] V :=
  ContinuousLinearMap.pi (fun p => entryProjection p.val.1 p.val.2)

/-- Measure the strictly lower entries and the weak upper entries of the
literal Gram error. -/
def gramIdentityCoordinates (g : Fin n → K) (X : M) : L × V :=
  (lowerProjection X, upperProjection (X.transpose * Matrix.diagonal g * X - Matrix.diagonal g))

/-- The joint derivative at the identity on the same matrix directions. -/
def gramIdentityCoordinateDerivative (g : Fin n → K) : M →L[K] L × V :=
  lowerProjection.prod (upperProjection.comp (gramDerivative (Matrix.diagonal g) 1))

theorem hasStrictFDerivAt_gramIdentityCoordinates (g : Fin n → K) :
    HasStrictFDerivAt (gramIdentityCoordinates g) (gramIdentityCoordinateDerivative g) (1 : M) :=
  lowerProjection.hasStrictFDerivAt.prodMk
    (upperProjection.hasStrictFDerivAt.comp 1 (hasStrictFDerivAt_gramError (Matrix.diagonal g) 1))

private theorem diagonalDerivative_entry (g : Fin n → K) (H : M) (a b : Fin n) :
    gramDerivative (Matrix.diagonal g) 1 H a b = g a * H a b + g b * H b a := by
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, add_comm, mul_comm]

private def restoreDirection (g : Fin n → K) (p : L × V) : M :=
  fun a b =>
    if h : b < a then p.1 ⟨(a,b), h⟩
    else if he : a = b then p.2 ⟨(a,b), he.le⟩ / (2 * g a)
    else
      (p.2 ⟨(a,b), le_of_not_gt h⟩ -
        g b * p.1 ⟨(b,a), lt_of_le_of_ne (le_of_not_gt h) he⟩) / g a

private theorem restoreDirection_left (g : Fin n → K) (hg : ∀ a, g a ≠ 0)
    (htwo : (2 : K) ≠ 0) :
    Function.LeftInverse (restoreDirection g) (gramIdentityCoordinateDerivative g) := by
  intro H
  ext a b
  unfold restoreDirection
  by_cases h : b < a
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    by_cases he : a = b
    · subst b
      rw [dite_eq_left rfl]
      change gramDerivative (Matrix.diagonal g) 1 H a a / (2 * g a) = H a a
      rw [diagonalDerivative_entry, ← two_mul, ← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero htwo (hg a))]
    · rw [dite_eq_right he]
      change (gramDerivative (Matrix.diagonal g) 1 H a b - g b * H b a) / g a = H a b
      rw [diagonalDerivative_entry, add_sub_cancel_right, mul_div_cancel_left₀ _ (hg a)]

private theorem restoreDirection_right (g : Fin n → K) (hg : ∀ a, g a ≠ 0)
    (htwo : (2 : K) ≠ 0) :
    Function.RightInverse (restoreDirection g) (gramIdentityCoordinateDerivative g) := by
  intro p
  apply Prod.ext
  · funext q
    change restoreDirection g p q.val.1 q.val.2 = p.1 q
    exact dite_eq_left q.property
  · funext q
    obtain ⟨⟨a,b⟩, hab⟩ := q
    change gramDerivative (Matrix.diagonal g) 1 (restoreDirection g p) a b = p.2 ⟨(a,b),hab⟩
    rw [diagonalDerivative_entry]
    have hn := not_lt_of_ge hab
    by_cases he : a = b
    · subst b
      rw [← two_mul, ← mul_assoc]
      simp only [restoreDirection, lt_irrefl, dite_false, dite_true]
      exact mul_div_cancel₀ _ (mul_ne_zero htwo (hg a))
    · have hl : a < b := lt_of_le_of_ne hab he
      simp only [restoreDirection, dite_eq_right hn, dite_eq_right he, dite_eq_left hl]
      rw [mul_div_cancel₀ _ (hg a), sub_add_cancel]

variable [CompleteSpace K]

/-- All strictly lower directions and symmetric error directions are
attained independently over the field. -/
def gramIdentityCoordinateLinearEquiv (g : Fin n → K) (hg : ∀ a, g a ≠ 0)
    (htwo : (2 : K) ≠ 0) : P ≃L[K] (L × V) := by
  let B : P →L[K] L × V := gramIdentityCoordinateDerivative g
  exact ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr (restoreDirection_left g hg htwo).injective)
    (LinearMap.range_eq_top.mpr (restoreDirection_right g hg htwo).surjective)

/-- Near the identity, the zero Gram-error slice gives a chart on the
isometry fibre. Its derivative reads back the strictly lower
parameters in the basis. -/
theorem gramIdentityLocalChart (g : Fin n → K) (hg : ∀ a, g a ≠ 0) (htwo : (2 : K) ≠ 0) :
    ∃ e : OpenPartialHomeomorph P (L × V), (e : P → L × V) = gramIdentityCoordinates g ∧
      (1 : M) ∈ e.source ∧
      let φ : L → M := fun x => e.symm (x, 0)
      let D := (gramIdentityCoordinateLinearEquiv g hg htwo).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl K L V)
      φ 0 = 1 ∧ HasStrictFDerivAt φ D 0 ∧
      (∀ v (p : Lower n), D v p.val.1 p.val.2 = v p) ∧
      (∀ᶠ x in 𝓝 (0 : L), φ x ∈ e.source ∧ lowerProjection (φ x) = x ∧
        (φ x).transpose * Matrix.diagonal g * φ x = Matrix.diagonal g) ∧
      (∀ X : M, id (α := P) X ∈ e.source → X.transpose * Matrix.diagonal g * X = Matrix.diagonal g →
        φ (lowerProjection X) = X) := by
  let A := gramIdentityCoordinateLinearEquiv g hg htwo
  let B : P →L[K] L × V := gramIdentityCoordinateDerivative g
  let F : P → L × V := gramIdentityCoordinates g
  have hA : (A : P →L[K] L × V) = B :=
    ContinuousLinearEquiv.coe_ofBijective B
      (LinearMap.ker_eq_bot.mpr (restoreDirection_left g hg htwo).injective)
      (LinearMap.range_eq_top.mpr (restoreDirection_right g hg htwo).surjective)
  have hf : HasStrictFDerivAt F (A : P →L[K] L × V) (1 : M) := by
    rw [hA]
    exact hasStrictFDerivAt_gramIdentityCoordinates g
  let e := hf.toOpenPartialHomeomorph F
  have he : (e : P → L × V) = F := hf.toOpenPartialHomeomorph_coe
  have hsrc : (1 : M) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hzero : F (1 : M) = (0, 0) := by
    apply Prod.ext
    · funext q
      change (1 : M) q.val.1 q.val.2 = 0
      simp [ne_of_gt q.property]
    · simp [F, gramIdentityCoordinates]
  have htarget : ((0 : L), (0 : V)) ∈ e.target := hzero ▸ hf.image_mem_toOpenPartialHomeomorph_target
  have hsymm : HasStrictFDerivAt (e.symm : L × V → P)
      A.symm.toContinuousLinearMap ((0 : L), (0 : V)) := by
    rw [← hzero]
    exact hf.to_localInverse
  let φ : L → M := fun x => e.symm (x, 0)
  refine ⟨e, he, hsrc, ?_⟩
  change φ 0 = 1 ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := e.left_inv hsrc
    rwa [he, hzero] at h
  · have hinl : HasStrictFDerivAt (fun x : L => (x, (0 : V)))
        (ContinuousLinearMap.inl K L V) (0 : L) :=
      (ContinuousLinearMap.inl K L V).hasStrictFDerivAt
    exact hsymm.comp (f := fun x : L => (x, (0 : V))) 0 hinl
  · intro v p
    have h : B (A.symm (v, 0)) = (v, 0) := by
      rw [← hA]
      exact A.apply_symm_apply (v, 0)
    exact congrFun (congrArg Prod.fst h) p
  · have hl : Tendsto (fun x : L => (x, (0 : V))) (𝓝 0) (𝓝 ((0 : L), (0 : V))) :=
      (ContinuousLinearMap.inl K L V).continuous.continuousAt
    filter_upwards [hl.eventually (e.open_target.mem_nhds htarget)] with x hx
    have h : F (φ x) = (x, 0) := by
      have heq := e.right_inv hx
      rwa [he] at heq
    refine ⟨e.map_target hx, congrArg Prod.fst h, ?_⟩
    let S := (φ x).transpose * Matrix.diagonal g * φ x - Matrix.diagonal g
    have hS : S.IsSymm := by
      simp [S, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
    have hz (a b : Fin n) (hab : a ≤ b) : S a b = 0 :=
      congrFun (congrArg Prod.snd h) ⟨(a,b),hab⟩
    apply sub_eq_zero.mp
    ext a b
    rcases le_total a b with hab | hba
    · exact hz a b hab
    · exact (congrFun (congrFun hS.eq b) a).trans (hz b a hba)
  · intro X hX hGram
    have hcoordinates : e X = (lowerProjection X, 0) := by
      rw [he]
      simp [F, gramIdentityCoordinates, hGram]
    change e.symm (lowerProjection X, 0) = X
    rw [← hcoordinates]
    exact e.left_inv hX

/-- **The identity chart, chosen once.** For nonzero diagonal entries and `2 ≠ 0`, this is
the inverse `x ↦ e.symm (x, 0)` of the chosen local chart of `gramIdentityLocalChart`; it is
a fixed function, so later statements can name the same chart. -/
def gramIdentityChart (g : Fin n → K) : L → M :=
  haveI := Classical.propDecidable ((∀ a, g a ≠ 0) ∧ (2 : K) ≠ 0)
  if h : (∀ a, g a ≠ 0) ∧ (2 : K) ≠ 0 then
    fun x => (Classical.choose (gramIdentityLocalChart g h.1 h.2)).symm (x, 0)
  else fun _ => 1

/-- **The properties of the fixed identity chart.** It sends `0` to `1`, has the lower-entry
readback derivative, reads back the strictly lower entries and takes values in the isometry
fibre near `0`, and every isometry near `1` is the chart value at its strictly lower entries. -/
theorem gramIdentityChart_spec (g : Fin n → K) (hg : ∀ a, g a ≠ 0) (htwo : (2 : K) ≠ 0) :
    let D := (gramIdentityCoordinateLinearEquiv g hg htwo).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl K L V)
    gramIdentityChart g 0 = 1 ∧ HasStrictFDerivAt (gramIdentityChart g) D 0 ∧
      (∀ v (p : Lower n), D v p.val.1 p.val.2 = v p) ∧
      (∀ᶠ x in 𝓝 (0 : L), (fun p : Lower n => gramIdentityChart g x p.val.1 p.val.2) = x ∧
        (gramIdentityChart g x).transpose * Matrix.diagonal g * gramIdentityChart g x =
          Matrix.diagonal g) ∧
      (∀ᶠ X in 𝓝 (1 : M), X.transpose * Matrix.diagonal g * X = Matrix.diagonal g →
        gramIdentityChart g (fun p : Lower n => X p.val.1 p.val.2) = X) := by
  have hchart : gramIdentityChart g =
      fun x => (Classical.choose (gramIdentityLocalChart g hg htwo)).symm (x, 0) := by
    unfold gramIdentityChart
    exact dif_pos (show (∀ a, g a ≠ 0) ∧ (2 : K) ≠ 0 from ⟨hg, htwo⟩)
  obtain ⟨he, hsrc, hφ0, hφ, hD, hnear, hconv⟩ :=
    Classical.choose_spec (gramIdentityLocalChart g hg htwo)
  set e := Classical.choose (gramIdentityLocalChart g hg htwo)
  dsimp only
  rw [hchart]
  refine ⟨hφ0, hφ, hD, ?_, ?_⟩
  · filter_upwards [hnear] with x hx
    exact ⟨hx.2.1, hx.2.2⟩
  · filter_upwards [e.open_source.mem_nhds hsrc] with X hX hGram
    exact hconv X hX hGram

/-- The derivative of the zero-error chart in matrix entries. -/
theorem gramIdentityLowerDerivative_apply (g : Fin n → K) (hg : ∀ a, g a ≠ 0)
    (htwo : (2 : K) ≠ 0) (x : L) (a b : Fin n) :
    let D := (gramIdentityCoordinateLinearEquiv g hg htwo).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl K L V)
    D x a b = if h : b < a then x ⟨(a, b), h⟩ else
      if h' : a < b then -(g b / g a) * x ⟨(b, a), h'⟩ else 0 := by
  let E := gramIdentityCoordinateLinearEquiv g hg htwo
  have hrestore : E.symm (x, 0) = restoreDirection g (x, 0) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (restoreDirection_right g hg htwo (x, 0)).symm
  change E.symm (x, 0) a b = _
  rw [hrestore]
  by_cases h : b < a
  · simp only [restoreDirection, dite_eq_left h]
  · by_cases h' : a < b
    · simp only [restoreDirection, dite_eq_right h, dite_eq_right (ne_of_lt h'),
        dite_eq_left h', Pi.zero_apply, zero_sub, div_eq_mul_inv, neg_mul]
      ac_rfl
    · have he : a = b := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
      simp [restoreDirection, he]

/-- In the scale-sorted basis, the same identity-chart derivative
takes integral strict-lower directions to integral matrices. -/
theorem gramIdentityLowerDerivative_mem_subring (A : Subring K) (π : A)
    (s : Fin n → ℕ) (hs : Monotone s) (u : Fin n → Aˣ)
    (g : Fin n → K) (hg : ∀ a, g a ≠ 0)
    (hGram : ∀ a, g a = (π : K) ^ s a * ((u a : A) : K))
    (htwo : (2 : K) ≠ 0) (x : L) (hx : ∀ p, x p ∈ A) (a b : Fin n) :
    let D := (gramIdentityCoordinateLinearEquiv g hg htwo).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl K L V)
    D x a b ∈ A := by
  dsimp only
  rw [gramIdentityLowerDerivative_apply]
  split
  · exact hx _
  split
  · rename_i hab
    let c : A := π ^ (s b - s a) * (↑(u b * (u a)⁻¹) : A)
    have hc : g b / g a = (c : K) := by
      apply (div_eq_iff (hg a)).2
      have hunit : u b * (u a)⁻¹ * u a = u b := by simp [mul_assoc]
      have hu : (↑(u b * (u a)⁻¹) : A) * (↑(u a) : A) = (↑(u b) : A) :=
        congrArg (fun v : Aˣ => (v : A)) hunit
      rw [hGram a, hGram b, ← Nat.sub_add_cancel (hs hab.le)]
      simp only [c, Subring.coe_mul, Subring.coe_pow, pow_add]
      rw [mul_mul_mul_comm, ← Subring.coe_mul, hu]
    rw [hc]
    exact A.mul_mem (A.neg_mem c.property) (hx _)
  · exact A.zero_mem

end LocalDensity.Odd.GramTransverseCoordinates
