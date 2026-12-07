import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderEtaleAnalytic
import LocalDensityMass.Invariants.StandardEtaleResidueRefinement

/-! The étale map can be localized further at a field-valued point.
The pointwise standard étale presentation then supplies the local analytic
evaluation, without changing the underlying chart. -/

noncomputable section

open Filter Function Set
open scoped Topology

namespace LocalDensityMass.Manuscript.Section08

universe u
variable {K : Type u} {E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E] [FiniteDimensional K E]

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] [Algebra A K]

/-- Lift the same continuous family through one nonvanishing denominator.
The values of every localized element remain continuous at the chosen point. -/
theorem choCylinder_awayFamily
    (x : E → S →ₐ[A] K) (a : E)
    (hcont : ∀ b : S, ContinuousAt (fun w => x w b) a)
    (g : S) (hg : x a g ≠ 0) :
    ∃ y : E → Localization.Away g →ₐ[A] K,
      (∀ᶠ w in 𝓝 a, (y w).comp (Algebra.algHom A S (Localization.Away g)) = x w) ∧
      ∀ b : Localization.Away g, ContinuousAt (fun w => y w b) a := by
  classical
  let j := Algebra.algHom A S (Localization.Away g)
  let y₀ : Localization.Away g →ₐ[A] K :=
    IsLocalization.Away.liftAlgHom g (isUnit_iff_ne_zero.mpr hg)
  let y (w : E) : Localization.Away g →ₐ[A] K :=
    if h : x w g ≠ 0 then IsLocalization.Away.liftAlgHom g (isUnit_iff_ne_zero.mpr h) else y₀
  have hnear : ∀ᶠ w in 𝓝 a, x w g ≠ 0 :=
    (hcont g).eventually_mem (isOpen_ne.mem_nhds hg)
  have hy : ∀ᶠ w in 𝓝 a, (y w).comp j = x w := by
    filter_upwards [hnear] with w hw
    rw [show y w = IsLocalization.Away.liftAlgHom g (isUnit_iff_ne_zero.mpr hw) from dif_pos hw]
    exact AlgHom.ext fun b =>
      IsLocalization.Away.lift_eq (S := Localization.Away g) (g := (x w).toRingHom)
        g (isUnit_iff_ne_zero.mpr hw) b
  refine ⟨y, hy, ?_⟩
  intro b
  obtain ⟨⟨v,s⟩, hvs⟩ := IsLocalization.surj (Submonoid.powers g) b
  have hs : x a (s : S) ≠ 0 := by
    obtain ⟨k, hk⟩ := s.property
    rw [← hk, map_pow]
    exact pow_ne_zero _ hg
  have hsn : ∀ᶠ w in 𝓝 a, x w (s : S) ≠ 0 :=
    (hcont (s : S)).eventually_mem (isOpen_ne.mem_nhds hs)
  apply ((hcont v).div (hcont (s : S)) hs).congr
  filter_upwards [hy, hsn] with w hw hws
  have h := congrArg (y w) hvs
  rw [map_mul] at h
  have h₁ := AlgHom.congr_fun hw v
  have h₂ := AlgHom.congr_fun hw (s : S)
  change y w (algebraMap S (Localization.Away g) v) = x w v at h₁
  change y w (algebraMap S (Localization.Away g) (s : S)) = x w (s : S) at h₂
  rw [h₁, h₂] at h
  exact ((eq_div_iff hws).mpr h).symm

/-- A continuous family of points of a finitely presented, formally étale
chart is analytic whenever its polynomial coordinates are analytic.
This applies pointwise even if the same global branch is not standard étale. -/
theorem choCylinder_formallyEtale_eval_analyticAt
    {ι : Type u} [Finite ι] [Algebra.FinitePresentation A S]
    (i : MvPolynomial ι A →ₐ[A] S)
    (he : letI : Algebra (MvPolynomial ι A) S := i.toAlgebra
      Algebra.FormallyEtale (MvPolynomial ι A) S)
    (x : E → S →ₐ[A] K) (a : E)
    (hcont : ∀ b : S, ContinuousAt (fun w => x w b) a)
    (hc : ∀ j : ι, AnalyticAt K (fun w => x w (i (MvPolynomial.X j))) a)
    (b : S) :
    AnalyticAt K (fun w => x w b) a := by
  obtain ⟨g, _, hg, _, hstd, _⟩ :=
    Section07.exists_standardEtaleResidueRefinement i he (x a)
  obtain ⟨y, hy, hY⟩ := choCylinder_awayFamily x a hcont g hg
  let R := MvPolynomial ι A
  let : Algebra R S := i.toAlgebra
  let : IsScalarTower A R S := IsScalarTower.of_algHom i
  let : Algebra.IsStandardEtale R (Localization.Away g) := hstd
  let P : StandardEtalePresentation R (Localization.Away g) :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let j := Algebra.algHom A S (Localization.Away g)
  have hc' (t : ι) : AnalyticAt K (fun w => y w (algebraMap R (Localization.Away g)
      (MvPolynomial.X t))) a := by
    apply (hc t).congr
    filter_upwards [hy] with w hw
    exact (AlgHom.congr_fun hw (i (MvPolynomial.X t))).symm
  apply (choCylinder_standardEtale_eval_analyticAt P y a hc' (hY P.x) (j b)).congr
  filter_upwards [hy] with w hw
  exact AlgHom.congr_fun hw b

end LocalDensityMass.Manuscript.Section08
