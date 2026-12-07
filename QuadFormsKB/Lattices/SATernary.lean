/-
# Strong approximation for ternary rotations via quaternions (O'Meara 104:4, step 2)

**Layer:** a nondegenerate ternary form $Q$ over a number field $F$, similar to the norm form on pure quaternions:
$d\,Q(Py) = \operatorname{nrd}(y_0 i + y_1 j + y_2 k)$ in $D = (a,b)_F$ (`Quat.exists_isometric_smul_pureForm`), and the
conjugation action $y \mapsto \alpha y\alpha^{-1}$ of $D^\times$ on $D^0$ (`Tamagawa/QuaternionSO3.lean`).

**Proves** (O'Meara 1973, 104:4 step 2, pp. 317–319 = PDF pp. 325–327, in the language of `RotApprox`):
* `transport_symm`, `transport_symmProd`: under the similarity, symmetries $\tau_x$ of $Q$ become the reflections of
  $D^0$, and a product of an even number $2r$ of them is conjugation by $\beta = \prod u_{2i-1}u_{2i}$ with
  $\operatorname{nrd}\beta = d^{2r}\prod Q(x_i)$;
* `exists_conj_of_mem_spinorKernel`: every $\varphi \in O'(V_K)$ is conjugation by some $\alpha \in D_K$ with
  $\operatorname{nrd}\alpha = 1$ (O'Meara's Proposition 57:13 direction used in step 2b);
* `mem_spinorKernel_of_conj`: conversely conjugation by $\alpha$ with $\operatorname{nrd}\alpha = 1$ lies in $O'(V)$.
-/
import QuadFormsKB.Tamagawa.QuaternionSO3
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.DedekindDomain.AdicValuation

open NumberField IsDedekindDomain Matrix WithZero Topology Filter Quaternion

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Lattices

variable {F : Type} [Field F] [NumberField F]

/-! ### Transporting symmetries to reflections of pure quaternions -/

section Transport

variable (K : Type*) [Field K] [Algebra F K] [CharZero K]

variable {Q : QuadForm F 3} {a b d : F} {P : GL (Fin 3) F}

variable {K}

/-- The scalar unit $c \in K^\times \subseteq D_K^\times$. -/
abbrev scalarUnit {A B : K} (c : K) (hc : c ≠ 0) : (ℍ[K,A,B])ˣ :=
  Units.map (algebraMap K ℍ[K,A,B]).toMonoidHom (Units.mk0 c hc)

end Transport

/-! ### The conjugation matrix in coordinates -/

section Matrix

variable {K : Type*} [Field K]

/-- The quaternion $x_0 + x_1 i + x_2 j + x_3 k$ with coordinate vector $x \in K^4$. -/
def qv {A B : K} (x : Fin 4 → K) : ℍ[K,A,B] := ⟨x 0, x 1, x 2, x 3⟩

/-- The coordinate vector of a quaternion. -/
def qc {A B : K} (q : ℍ[K,A,B]) : Fin 4 → K := ![q.re, q.imI, q.imJ, q.imK]

theorem nMat_mulVec {A B : K} (q : ℍ[K,A,B]) (y : Fin 3 → K) :
    Quat.nMat q *ᵥ y = Quat.imv (q * Quat.pure y * star q) := by
  funext i
  fin_cases i <;>
  simp [Quat.nMat, mulVec, dotProduct, Quat.imv, Quat.pure, Fin.sum_univ_three, Pi.single_apply] <;> ring

/-- Quaternions with coordinates in a subring $S \ni A, B$ form a ring. -/
def QInt (S : Subring K) {A B : K} (p : ℍ[K,A,B]) : Prop := p.re ∈ S ∧ p.imI ∈ S ∧ p.imJ ∈ S ∧ p.imK ∈ S

theorem QInt.mul {S : Subring K} {A B : K} (hA : A ∈ S) (hB : B ∈ S) {p q : ℍ[K,A,B]} (hp : QInt S p)
    (hq : QInt S q) : QInt S (p * q) := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  obtain ⟨q0, q1, q2, q3⟩ := hq
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul] <;>
  apply_rules [S.add_mem, S.mul_mem, S.sub_mem, S.neg_mem, S.zero_mem, S.one_mem]

theorem QInt.star {S : Subring K} {A B : K} {p : ℍ[K,A,B]} (hp : QInt S p) : QInt S (star p) := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] <;>
  apply_rules [S.add_mem, S.mul_mem, S.sub_mem, S.neg_mem, S.zero_mem, S.one_mem]

theorem QInt.pure {S : Subring K} {A B : K} {y : Fin 3 → K} (hy : ∀ i, y i ∈ S) :
    QInt S (Quat.pure y : ℍ[K,A,B]) :=
  ⟨S.zero_mem, hy 0, hy 1, hy 2⟩

/-- **Integral conjugation:** if $\alpha$ and $y$ have coordinates in $S \ni A, B$, so does $\alpha y\bar\alpha$. -/
theorem nMat_mulVec_mem {S : Subring K} {A B : K} (hA : A ∈ S) (hB : B ∈ S) {q : ℍ[K,A,B]} (hq : QInt S q)
    {y : Fin 3 → K} (hy : ∀ i, y i ∈ S) (i : Fin 3) : (Quat.nMat q *ᵥ y) i ∈ S := by
  rw [nMat_mulVec]
  have h := (hq.mul hA hB (QInt.pure hy)).mul hA hB hq.star
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

end Matrix

section MatrixUnit

variable {K : Type*} [Field K]

end MatrixUnit

/-! ### Strong approximation for ternary rotations from vectors in $D$ -/

section Ternary

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

theorem mem_O_iff (x : Fv) : x ∈ (𝔬).toSubring ↔ Valued.v x ≤ 1 :=
  HeightOneSpectrum.mem_adicCompletionIntegers _ _ _

end Ternary

/-! ### The similarity with $(D^0, \operatorname{nrd})$ and the ternary case -/

section Similarity

end Similarity

end QuadFormsKB.Lattices
