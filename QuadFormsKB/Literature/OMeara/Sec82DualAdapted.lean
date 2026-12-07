/-
# O'Meara, *Introduction to Quadratic Forms*, §82F

In an adapted basis, the dual lattice is the sum of the rank-one lattices on the
biorthogonal basis vectors with reciprocal coefficient ideals (`dual_eq_of_adapted`).
Adapted from QuadFormsKB's `Sec82Isom`, `Sec82Dual`, `Sec82Scale`, and
`Sec82Volume` (Apache-2.0).
-/
import QuadFormsKB.Literature.OMeara.Sec82
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

open QuadraticMap Submodule Module
open scoped Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.OMeara

section Field

variable {R : Type*} [CommRing R] {F : Type*} [Field F] [Algebra R F] [Invertible (2 : F)]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower R F V]
variable (Q : QuadraticForm F V)

/-- $B(x, y) = \tfrac12(Q(x+y) - Q(x) - Q(y))$. -/
theorem bil_eq_half (x y : V) : bil Q x y = (Q (x + y) - Q x - Q y) / 2 := by
  rw [Q_add]
  have : (2 : F) ≠ 0 := two_ne_zero' F
  field_simp
  ring

end Field

section Defs

variable {R : Type*} [CommRing R] {F : Type*} [Field F] [Algebra R F] [Invertible (2 : F)]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower R F V]
variable (Q : QuadraticForm F V)

/-- **The dual of a lattice** $L^\# = \{x \in FL : B(x, L) \subseteq \mathfrak o\}$ (O'Meara 1963, §82F, p. 230;
O'Meara defines it for regular $L$). -/
@[kb "omeara1963" "§82F, p. 230 (the dual L#)"]
def dual (L : Submodule R V) : Submodule R V where
  carrier := {x | x ∈ span F (L : Set V) ∧ ∀ y ∈ L, bil Q x y ∈ (1 : Submodule R F)}
  add_mem' := by
    rintro x x' ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, fun z hz => ?_⟩
    rw [bil_add_left]; exact add_mem (hx' z hz) (hy' z hz)
  zero_mem' := ⟨zero_mem _, fun z _ => by simp [bil]⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨?_, fun z hz => ?_⟩
    · rw [← algebraMap_smul F c x]; exact smul_mem _ _ hx
    · rw [bil_rsmul_left, ← Algebra.smul_def]; exact smul_mem _ c (hx' z hz)

theorem mem_dual {L : Submodule R V} {x : V} :
    x ∈ dual Q L ↔ x ∈ span F (L : Set V) ∧ ∀ y ∈ L, bil Q x y ∈ (1 : Submodule R F) := Iff.rfl

end Defs

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F] [Invertible (2 : F)]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower R F V]
variable (Q : QuadraticForm F V)

/-- Elements of `a • span R {z}` are the `γ • z` with `γ ∈ a`. -/
theorem mem_smul_span_singleton_iff' (a : Submodule R F) (z x : V) :
    x ∈ a • span R {z} ↔ ∃ γ ∈ a, x = γ • z := by
  constructor
  · intro h
    refine Submodule.smul_induction_on h (fun r hr n hn => ?_) ?_
    · obtain ⟨c, rfl⟩ := mem_span_singleton.1 hn
      refine ⟨r * algebraMap R F c, ?_, ?_⟩
      · rw [mul_comm, ← Algebra.smul_def]; exact a.smul_mem c hr
      · rw [← algebraMap_smul F c z, smul_smul]
    · rintro x y ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
      exact ⟨g + h, add_mem hg hh, by rw [add_smul]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact smul_mem_smul hγ (mem_span_singleton_self z)

/-- Membership in an adaptation `⨆ aᵢ • R xᵢ`: coordinates `cᵢ ∈ aᵢ`. -/
theorem mem_iSup_smul_span_iff_exists {ι : Type*} [Fintype ι] (a : ι → Submodule R F) (x : ι → V)
    (v : V) : v ∈ ⨆ i, a i • span R {x i} ↔ ∃ c : ι → F, (∀ i, c i ∈ a i) ∧ v = ∑ i, c i • x i := by
  classical
  constructor
  · intro hv
    refine Submodule.iSup_induction _
      (motive := fun v => ∃ c : ι → F, (∀ i, c i ∈ a i) ∧ v = ∑ i, c i • x i) hv ?_ ?_ ?_
    · intro i v hv
      obtain ⟨γ, hγ, rfl⟩ := (mem_smul_span_singleton_iff' _ _ _).1 hv
      refine ⟨Pi.single i γ, fun j => ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hγ
        · simp [h]
      · simp [Pi.single_apply]
    · exact ⟨0, fun i => zero_mem _, by simp⟩
    · rintro u w ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro ⟨c, hc, rfl⟩
    exact sum_mem fun i _ => mem_iSup_of_mem i (smul_mem_smul (hc i) (mem_span_singleton_self _))

/-- A non-zero multiple of each `xᵢ` lies in the adaptation. -/
theorem exists_ne_zero_smul_mem_adapted {ι : Type*} (a : ι → Submodule R F) (ha : ∀ i, a i ≠ ⊥)
    (x : ι → V) (i : ι) : ∃ α : F, α ≠ 0 ∧ α • x i ∈ ⨆ j, a j • span R {x j} := by
  obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ha i)
  refine ⟨α, hα0, mem_iSup_of_mem i ?_⟩
  simpa using smul_mem_smul hα (mem_span_singleton_self (x i))

/-- The `F`-span of an adaptation is the span of the family. -/
theorem span_adapted {ι : Type*} [Fintype ι] (a : ι → Submodule R F) (ha : ∀ i, a i ≠ ⊥) (x : ι → V) :
    span F ((⨆ i, a i • span R {x i} : Submodule R V) : Set V) = span F (Set.range x) := by
  apply le_antisymm
  · rw [span_le]
    intro l hl
    obtain ⟨c, -, rfl⟩ := (mem_iSup_smul_span_iff_exists a x l).1 hl
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨α, hα0, hα⟩ := exists_ne_zero_smul_mem_adapted a ha x i
    have : x i = α⁻¹ • (α • x i) := by rw [smul_smul, inv_mul_cancel₀ hα0, one_smul]
    rw [this]
    exact smul_mem _ _ (subset_span hα)

/-- $B(\sum_i c_iy_i, \gamma x_j) = c_j\gamma$ for biorthogonal families. -/
theorem bil_biorth_smul {r : ℕ} (x y : Fin r → V)
    (hxy : ∀ i j, bil Q (x i) (y j) = if i = j then 1 else 0) (c : Fin r → F) (γ : F) (i : Fin r) :
    bil Q (∑ j, c j • y j) (γ • x i) = c i * γ := by
  rw [bil_sum_left]
  simp only [bil_smul_left, bil_smul_right]
  have : ∀ j, bil Q (y j) (x i) = if i = j then 1 else 0 := fun j => by rw [bil_comm]; exact hxy i j
  simp [this, mul_comm]

/-- $B(\sum_i c_iy_i, \sum_j \gamma_jx_j) = \sum_i c_i\gamma_i$ for biorthogonal families. -/
theorem bil_sum_biorth {r : ℕ} (x y : Fin r → V)
    (hxy : ∀ i j, bil Q (x i) (y j) = if i = j then 1 else 0) (c γ : Fin r → F) :
    bil Q (∑ i, c i • y i) (∑ j, γ j • x j) = ∑ i, c i * γ i := by
  rw [bil_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bil_biorth_smul Q x y hxy c (γ j) j, mul_comm]

/-- A family biorthogonal to another is linearly independent. -/
theorem linearIndependent_of_biorth {r : ℕ} (x y : Fin r → V)
    (hxy : ∀ i j, bil Q (x i) (y j) = if i = j then 1 else 0) : LinearIndependent F y := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (bil Q (x i)) hc
  rw [bil_sum_right] at this
  simpa [bil_smul_right, hxy] using this

/-- A biorthogonal family in the span of an independent family spans the same space. -/
theorem span_biorth_eq {r : ℕ} (x y : Fin r → V) (hx : LinearIndependent F x)
    (hy : ∀ j, y j ∈ span F (Set.range x))
    (hxy : ∀ i j, bil Q (x i) (y j) = if i = j then 1 else 0) :
    span F (Set.range y) = span F (Set.range x) := by
  have hyi : LinearIndependent F y := linearIndependent_of_biorth Q x y hxy
  have : FiniteDimensional F (span F (Set.range x)) := FiniteDimensional.span_of_finite F (Set.finite_range x)
  exact Submodule.eq_of_le_of_finrank_eq (span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j))
    (by rw [finrank_span_eq_card hyi, finrank_span_eq_card hx])

/-- **The dual in an adapted base** (O'Meara 1963, §82F, p. 230). If $L = \mathfrak a_1x_1 + \cdots + \mathfrak a_rx_r$
with $x_1, \dots, x_r$ a base of $FL$ and fractional ideals $\mathfrak a_i$, and $y_1, \dots, y_r \in FL$ is the dual
base ($B(x_i, y_j) = \delta_{ij}$), then $L^\# = \mathfrak a_1^{-1}y_1 + \cdots + \mathfrak a_r^{-1}y_r$. -/
@[kb "omeara1963" "§82F, p. 230 (L# = a₁⁻¹y₁ + ⋯ + a_r⁻¹y_r)"]
theorem dual_eq_of_adapted {r : ℕ} (x : Fin r → V) (hx : LinearIndependent F x) (a : Fin r → Submodule R F)
    (ha : ∀ i, (a i).FG ∧ a i ≠ ⊥) (y : Fin r → V)
    (hy : ∀ j, y j ∈ span F (Set.range x)) (hxy : ∀ i j, bil Q (x i) (y j) = if i = j then 1 else 0) :
    dual Q (⨆ i, a i • span R {x i}) = ⨆ i, (1 / a i) • span R {y i} := by
  have hyi : LinearIndependent F y := linearIndependent_of_biorth Q x y hxy
  have hspan : span F (Set.range y) = span F (Set.range x) := span_biorth_eq Q x y hx hy hxy
  have hLspan : span F ((⨆ i, a i • span R {x i} : Submodule R V) : Set V) = span F (Set.range y) := by
    rw [span_adapted a (fun i => (ha i).2) x, hspan]
  ext z
  rw [mem_dual, hLspan, mem_iSup_smul_span_iff_exists]
  constructor
  · rintro ⟨hz, hB⟩
    obtain ⟨β, rfl⟩ := (mem_span_range_iff_exists_fun F).1 hz
    refine ⟨β, fun i => ?_, rfl⟩
    rw [Submodule.mem_div_iff_forall_mul_mem]
    intro γ hγ
    have hmem : γ • x i ∈ (⨆ i, a i • span R {x i} : Submodule R V) :=
      mem_iSup_of_mem i (smul_mem_smul hγ (mem_span_singleton_self _))
    have := hB _ hmem
    rwa [bil_biorth_smul Q x y hxy β γ i] at this
  · rintro ⟨c, hc, rfl⟩
    refine ⟨sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩), fun l hl => ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := (mem_iSup_smul_span_iff_exists a x l).1 hl
    rw [bil_sum_biorth Q x y hxy]
    exact sum_mem fun i _ => (Submodule.mem_div_iff_forall_mul_mem.1 (hc i)) _ (hγ i)

end Dedekind

end QuadFormsKB.OMeara
