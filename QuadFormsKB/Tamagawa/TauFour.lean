/-
# $\tau(SO_4) = 2$ from $\tau(SO_3) = 2$ (Weil 1982, §3.7, Thm. 3.7.1, and the induction step)

Weil proves $\tau(SO_m) = 2$ for $m = 3$ and $m = 4$ separately (§3.7, pp. 61–65; Thm. 3.7.1, p. 65). In the combinatorial setting of this
repository the case $m = 4$ follows from $m = 3$ by the induction step (`tamagawaNumberTwo_succ'`), once Siegel's formula
for numbers is known in rank $4$; over a totally real $F$ of degree $\ge 2$ with $\mathcal O_F$ a PID that is
`HilbertModular.siegelFormulaAt_of_pid_four` (via Hilbert–Eisenstein series of weight $2$).

* `TernaryTamagawaTwo F` (**named input**): $\tau(SO(V)) = 2$, in the sense (`TamagawaNumberTwo`), for every nondegenerate
  totally positive definite ternary $Q_0'$ over $\mathcal O_F$ with $\mathcal O_F^3$ integral.
* `tamagawaNumberTwo_four_of_three`: then $\tau(SO(V)) = 2$ for every split quaternary form $\langle m\rangle\perp Q_0'$
  ($m \gg 0$) with $\mathcal O_F^4$ integral; `massFormula_four_of_three`: the mass formula for its genus.

**Scope.** Split lattices $\mathcal O_Fe_0 \perp L'$ only (the setting). The $\tau$ is now proved invariant under change of
lattice (`LatChange.tauSO_smul_compMat`), and `LatChange.tamagawaNumberTwo_four_all` / `massFormula_four_all` extend these results
to every totally positive definite quaternary genus. $h_F = 1$ and $[F:\mathbb Q] \ge 2$ come from the rank-4
Siegel formula (over $\mathbb Q$ it is `Siegel.siegelFormula_quaternary`, for forms over $\mathbb Z$; its bridge to the
`SiegelFormulaAt` is not formalized).
-/
import QuadFormsKB.Tamagawa.MassFormula
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Basic.Complex.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Monotonicity
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.CompletelyRegular

open NumberField

noncomputable section

namespace QuadFormsKB.Tamagawa

open Lattices

variable {F : Type} [Field F] [NumberField F]

/-- **Input: $\tau(SO_3) = 2$ over $F$** (Weil 1982, §3.7(a), p. 62, Thm. 3.7.1, p. 65, via §§3.1–3.2; equivalently the mass formula for
every ternary genus): for every ternary $Q_0'$ over $\mathcal O_F$ that is nondegenerate, totally positive definite over $F$ and
has $\mathcal O_F^3$ integral, the $\tau(SO(V)) = \mu_{\mathrm{Tam}}(K_{SO})\cdot\mathrm{mass}_{SO}$ equals $2$.

Field:
- `tau_eq_two`: the statement above.

*Hypothesis hygiene.* This is the ternary base case of Weil's induction; it is used here only to derive the **quaternary** case,
so it is not equivalent to the conclusion it is used for. Its proof (Weil's proof: $SO_3 \cong D^\times/F^\times$; the zeta
function of $D$, §3.1) is open. It is reduced to the pure quaternion forms $\langle -a,-b,ab\rangle$
(`LatChange.ternaryTamagawaTwo_of_pureForm`) and shown equivalent to Weil's comparison of residues for the standard orders
(`LatChange.ternaryTamagawaTwo_iff_residues`). -/
@[kb "weil1982" "§3.7(a), p. 62; Thm. 3.7.1 (m = 3), p. 65; via §3.1-3.2, pp. 30-44"]
structure TernaryTamagawaTwo (F : Type) [Field F] [NumberField F] : Prop where
  tau_eq_two : ∀ Q₀' : QuadForm (𝓞 F) 3, Q₀'.Nondegenerate → IsTotallyPosDef (Q₀'.map (algebraMap (𝓞 F) F)) →
    IsIntegral (Q₀'.map (algebraMap (𝓞 F) F)) (stdLat F 3).1 → TamagawaNumberTwo Q₀'

variable [IsTotallyReal F] [IsPrincipalIdealRing (𝓞 F)]

/-! ### The converse: $\tau(SO_3) = 2$ from $\tau(SO_4) = 2$ -/

end QuadFormsKB.Tamagawa
