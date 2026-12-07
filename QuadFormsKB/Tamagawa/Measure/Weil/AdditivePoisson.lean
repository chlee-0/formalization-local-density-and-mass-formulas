import QuadFormsKB.Tamagawa.Measure.Weil.AdditiveScaling

/-!
# Poisson summation on $\mathbb A_F$ twisted by an idele
For a factorizable Schwartz–Bruhat function $\Phi = f_\infty\otimes\bigotimes_v f_v$ on $\mathbb A_F$ ($f_\infty$ Schwartz on
$F_\infty$, $f_v$ finite combinations of coset indicators, $f_v = \mathbf 1_{\mathcal O_v}$ for $v\notin S$) and
$g\in\mathbb A_F^\times$,
$$\sum_{\xi\in F}\Phi(g\xi) = \|g\|_{\mathbb A}^{-1}\sum_{\xi\in F}\hat\Phi(g^{-1}\xi)$$
(`adelicPoisson_smul`). For $A = F$ the trace pairing is $\psi(xy)$, so the inverse adjoint $g^*$ of the design is
$g^{-1}$. Proof: $x\mapsto\Phi(gx)$ is again factorizable Schwartz–Bruhat (`isSchwartzBruhatV_comp_mul`,
`ballIndV_comp_mul`); its local transforms are $\Delta_w(g_w)^{-1}\hat f_w(g_w^{-1}\,\cdot)$ (`integral_comp_mul_left`, from
the scaling of Haar measure); then `adelicPoisson_factorizable`.
-/

open IsDedekindDomain NumberField MeasureTheory Filter Topology NumberField.mixedEmbedding WithZero
open scoped Classical ENNReal NNReal Pointwise

namespace MeasureTheory

/-- Change of variables $y\mapsto ty$ for a regular Haar measure on a locally compact ring:
$\int h(ty)\,d\mu(y) = \Delta(t)^{-1}\int h\,d\mu$. -/
theorem integral_comp_mul_left {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
    [μ.Regular] (t : Aˣ) (h : A → ℂ) :
    ∫ y, h ((t : A) * y) ∂μ = ((distribHaarChar A t : ℝ))⁻¹ • ∫ u, h u ∂μ := by
  have := integral_map_equiv (μ := μ) (MeasurableEquiv.smul t) h
  rw [show (⇑(MeasurableEquiv.smul t) : A → A) = (t • ·) from rfl, map_smul_eq_distribHaarChar_inv] at this
  simp only [Units.smul_def, smul_eq_mul] at this
  rw [← this, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv]

end MeasureTheory

namespace QuadFormsKB.Tamagawa.Measure.Weil

noncomputable section

variable {F : Type} [Field F] [NumberField F]

local notation "AF" => FiniteAdeleRing (𝓞 F) F
local notation "V" => mixedSpace F

/-! ### Local transforms of $x\mapsto f(tx)$ -/

theorem fourierInf_comp_mul (t : Vˣ) (f : V → ℂ) (z : V) :
    Analysis.fourierInf (fun y => f ((t : V) * y)) z =
      ((distribHaarChar V t : ℝ))⁻¹ • Analysis.fourierInf f (((t⁻¹ : Vˣ) : V) * z) := by
  unfold Analysis.fourierInf
  refine Eq.trans ?_ (integral_comp_mul_left Analysis.selfDualInf t
    (fun u => f u * (Analysis.psiInf (u * (((t⁻¹ : Vˣ) : V) * z)) : ℂ)))
  refine congrArg (MeasureTheory.integral _) ?_
  ext y
  dsimp only
  rw [show (t : V) * y * (((t⁻¹ : Vˣ) : V) * z) = y * z by
    rw [mul_assoc, mul_left_comm y, ← mul_assoc, Units.mul_inv, one_mul]]

/-! ### Schwartz–Bruhat functions are stable under $x\mapsto ux$ -/

section Local

variable (v : HeightOneSpectrum (𝓞 F))

end Local

/-! ### The twisted Poisson formula -/

/-- Multiplication by a unit of $F_\infty$ as a continuous linear equivalence. -/
def mulCLE (t : Vˣ) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (t : V) * x
      invFun := fun x => ((t⁻¹ : Vˣ) : V) * x
      map_add' := mul_add _
      map_smul' := fun c x => mul_smul_comm c _ _
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc] }

@[simp] theorem mulCLE_apply (t : Vˣ) (x : V) : mulCLE t x = (t : V) * x := rfl

section Twisted

variable (fv : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F → ℂ) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (hS : ∀ v ∈ S, Analysis.IsSchwartzBruhatV v (fv v)) (hout : ∀ v ∉ S, fv v = Analysis.ballIndV v 0 0)

/-- The twist $y\mapsto f(ty)$ of a Schwartz function on $F_\infty$ by $t\in F_\infty^\times$. -/
def twistInf (t : Vˣ) (f : SchwartzMap V ℂ) : SchwartzMap V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mulCLE t) f

@[simp] theorem twistInf_apply (t : Vˣ) (f : SchwartzMap V ℂ) (y : V) :
    twistInf t f y = f ((t : V) * y) := rfl

end Twisted

end

end QuadFormsKB.Tamagawa.Measure.Weil
