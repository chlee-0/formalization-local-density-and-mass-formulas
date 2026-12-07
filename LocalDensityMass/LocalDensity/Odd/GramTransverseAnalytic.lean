module

public import LocalDensityMass.LocalDensity.Odd.GramTransverseAdic
public import LocalDensityMass.LocalDensity.Odd.GramTransverseJacobian
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The analytic inverse of the normalized odd Gram coordinates on the integral chart. -/

@[expose] public noncomputable section

open Filter Set Topology

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "V" => Upper n → K

private theorem upperEntry_analyticAt (a b : Fin n) (z : V) :
    AnalyticAt K (fun v : V => upperEntry v a b) z := by
  by_cases h : a ≤ b
  · let q : Upper n := ⟨(a, b), h⟩
    have hproj : AnalyticAt K (fun v : V => v q) z :=
      (ContinuousLinearMap.proj (R := K) (φ := fun _ : Upper n => K) q).analyticAt z
    simpa only [upperEntry, dite_eq_left h] using hproj
  · simpa only [upperEntry, dite_eq_right h] using
      (analyticAt_const : AnalyticAt K (fun _ : V => (0 : K)) z)

/-- The normalized upper Gram polynomial is analytic over the field. -/
theorem normalizedCoordinates_analyticAt (π : K) (s : Fin n → ℕ) (u : Fin n → Kˣ)
    (j : ℕ) (z : V) : AnalyticAt K (normalizedCoordinates π s u j) z := by
  unfold normalizedCoordinates normalizedMap nonlinear
  apply analyticAt_pi_iff.mpr
  intro q
  have hproj : AnalyticAt K (fun v : V => v q) z :=
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Upper n => K) q).analyticAt z
  refine (analyticAt_const.mul hproj).add (Finset.analyticAt_fun_sum _ ?_)
  intro t _
  exact analyticAt_const.mul
    ((upperEntry_analyticAt t q.val.1 z).mul (upperEntry_analyticAt t q.val.2 z))

variable [CompleteSpace K]

/-- At each nonsingular point the field polynomial has an analytic local inverse. -/
theorem normalizedCoordinates_localAnalyticInverse (π : K) (hπ : π ≠ 0)
    (s : Fin n → ℕ) (u : Fin n → Kˣ) (j : ℕ) (hs : ∀ a, s a ≤ j) (z : V)
    (hdet : (LinearMap.toMatrix' (normalizedDerivative π s u j z).toLinearMap).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph V V, (e : V → V) = normalizedCoordinates π s u j ∧
      z ∈ e.source ∧ AnalyticAt K e.symm (normalizedCoordinates π s u j z) := by
  let D := normalizedDerivative π s u j z
  let B := LinearMap.toMatrix' D.toLinearMap
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hmul : B.mulVec = D := by
    change (Matrix.toLin' B : V → V) = D
    rw [show Matrix.toLin' B = D.toLinearMap from LinearMap.toMatrix'.symm_apply_apply _]
    rfl
  have hinj : Function.Injective D := hmul ▸ Matrix.mulVec_injective_iff_isUnit.mpr hB
  have hsurj : Function.Surjective D := hmul ▸ Matrix.mulVec_surjective_iff_isUnit.mpr hB
  let d := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hd : (d : V →L[K] V) = D := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hf : HasStrictFDerivAt (normalizedCoordinates π s u j) (d : V →L[K] V) z := by
    rw [hd]
    exact hasStrictFDerivAt_normalizedCoordinates π hπ s u j hs z
  let e := hf.toOpenPartialHomeomorph (normalizedCoordinates π s u j)
  have he : (e : V → V) = normalizedCoordinates π s u j := hf.toOpenPartialHomeomorph_coe
  have hz : z ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  refine ⟨e, he, hz, ?_⟩
  have ha : AnalyticAt K e z := he.symm ▸ normalizedCoordinates_analyticAt π s u j z
  have hd' : fderiv K e z = (d : V →L[K] V) := by
    rw [he]
    exact hf.hasFDerivAt.fderiv
  simpa only [he] using e.analyticAt_symm' hz ha hd'

/-- The local analytic branch agrees with the integral inverse on a neighborhood
of the image point, for any open adically complete integral receiver. -/
theorem integralCoordinatesEquiv_localAnalyticInverse
    (A : Subring K) (hA : IsOpen (A : Set K)) (I : Ideal A) [IsAdicComplete I A]
    (π : A) (hπK : (π : K) ≠ 0) (hπ : π ∈ I) (s : Fin n → ℕ)
    (u : Fin n → Aˣ) (j : ℕ) (hTwo : IsUnit (2 : A)) (hs : ∀ a, s a < j)
    (z : Upper n → A)
    (hdet : (LinearMap.toMatrix'
      (normalizedDerivative (π : K) s (fun a => Units.map A.subtype.toMonoidHom (u a))
        j (fun q => (z q : K))).toLinearMap).det ≠ 0) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let F := normalizedCoordinates (π : K) s (fun a => Units.map A.subtype.toMonoidHom (u a)) j
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    ∃ e : OpenPartialHomeomorph V V, (e : V → V) = F ∧
      incl z ∈ e.source ∧ AnalyticAt K e.symm (incl (E z)) ∧
      ∀ᶠ y in 𝓝 (incl (E z)), ∀ t : Upper n → A, incl t = y → e.symm y = incl (E.symm t) := by
  dsimp only
  let incl : (Upper n → A) → V := fun x q => (x q : K)
  let F := normalizedCoordinates (π : K) s (fun a => Units.map A.subtype.toMonoidHom (u a)) j
  let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
  have hmap (x : Upper n → A) : F (incl x) = incl (E x) :=
    normalizedCoordinates_map A.subtype π s u j x
  obtain ⟨e, he, hz, ha⟩ := normalizedCoordinates_localAnalyticInverse
    (π : K) hπK s _ j (fun a => (hs a).le) (incl z) hdet
  have heF : (e : V → V) = F := he
  have hez : e (incl z) = incl (E z) := by rw [heF, hmap]
  have hy : incl (E z) ∈ e.target := hez ▸ e.map_source hz
  have hback : e.symm (incl (E z)) = incl z := by rw [← hez, e.left_inv hz]
  have haF : AnalyticAt K e.symm (F (incl z)) := ha
  rw [hmap] at haF
  refine ⟨e, heF, hz, haF, ?_⟩
  let S : Set V := {x | ∀ q, x q ∈ A}
  have hS : IsOpen S := by
    have hset : S = ⋂ q : Upper n, (fun v : V => v q) ⁻¹' (A : Set K) := by
      ext v
      simp [S]
    rw [hset]
    exact isOpen_iInter_of_finite fun q => hA.preimage (continuous_apply q)
  have hmem : ∀ᶠ y in 𝓝 (incl (E z)), e.symm y ∈ S :=
    (e.continuousAt_symm hy).eventually_mem (hS.mem_nhds (by rw [hback]; exact fun q => (z q).property))
  have hincl : Function.Injective incl := fun x x' h =>
    funext fun q => Subtype.ext (congrFun h q)
  filter_upwards [hmem, e.open_target.mem_nhds hy] with y hyS hyt t hty
  let x : Upper n → A := fun q => ⟨e.symm y q, hyS q⟩
  have hx : incl x = e.symm y := rfl
  have hEx : E x = t := hincl (by
    rw [← hmap, hx, ← heF, e.right_inv hyt]
    exact hty.symm)
  rw [← hx, ← hEx, E.symm_apply_apply]

end LocalDensity.Odd.GramTransverseCoordinates
