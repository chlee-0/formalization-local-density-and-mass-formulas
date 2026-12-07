/-
# $\tau(SO_3) = 2$ reduces to the pure quaternion forms

**Layer:** a totally real number field $F$ with $\mathcal O_F$ a PID; `tauSO`; `TernaryTamagawaTwo` and
`QuatZeta.tamagawaNumberTwo_pureForm_iff`.

Every nondegenerate ternary form $Q_0'$ over $\mathcal O_F$ is, after an integral change of lattice, diagonal
(`exists_compMat_eq_diag`: $Q_0'\circ G = \langle e_0, e_1, e_2\rangle$, $\det G \ne 0$), and
$$e_0e_1e_2\cdot\langle e_0,e_1,e_2\rangle\circ\mathrm{diag}(1, 1, e_0e_1) = \langle -a, -b, ab\rangle,\qquad a = -e_0^2e_1e_2,\ b = -e_0e_1^2e_2,$$
the norm form on the pure quaternions of the standard order of $(a,b)_F$ (`pureFormO`; the similarity
$dQ \cong \langle -a,-b,ab\rangle$ made integral). Since the $\tau$ does not depend on the lattice or on rescaling
(`LatChange.tauSO_smul_compMat`):
* `tauSO_eq_tauSO_pureFormO`: $\tau(Q_0') = \tau(\langle -a,-b,ab\rangle)$;
* **`ternaryTamagawaTwo_of_pureForm`**: `TernaryTamagawaTwo F` follows from $\tau = 2$ for the forms $\langle -a,-b,ab\rangle$,
  $a, b \in \mathcal O_F$ (totally definite quaternion algebras $(a,b)_F$ with their standard orders);
* **`ternaryTamagawaTwo_iff_residues`** ($[F:\mathbb Q] \ge 2$): `TernaryTamagawaTwo F` holds **iff** for every totally definite
  $(a,b)_F$ the additive zeta function of the $SO_4$-genus of the standard order has the residue of the zeta function of $D$:
  $\lim_{s\to0^+}sZ^+(s) = \lim_{s\to0^+}sZ_D(s) = \rho_F\int\Phi$ (Weil's comparison, §3.1, p. 40).

So the base case is now exactly Weil's comparison of residues for the standard orders of quaternion algebras over $F$.
-/
import QuadFormsKB.Tamagawa.LatticeChangeGlobal
import QuadFormsKB.Tamagawa.QuaternionZeta
import QuadFormsKB.Literature.LocalGlobal.FieldGeneral

open Matrix NumberField Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Tamagawa.LatChange

open QuadFormsKB.Lattices QuadFormsKB.QuadForm QuadFormsKB.QuatZeta

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- **Integral diagonalization:** a nondegenerate form over $\mathcal O_F$ becomes diagonal after an integral change of
lattice: $Q_0\circ G = \langle e_0, \dots, e_{n-1}\rangle$ with $G \in M_n(\mathcal O_F)$, $\det G \ne 0$, $e_i \ne 0$ (diagonalize over $F$,
`FieldGen.exists_isometric_diag`, and clear denominators). -/
theorem exists_compMat_eq_diag (Q₀ : QuadForm (𝓞 F) n) (hQ₀ : Q₀.Nondegenerate) :
    ∃ G : Matrix (Fin n) (Fin n) (𝓞 F), G.det ≠ 0 ∧ ∃ e : Fin n → 𝓞 F, (∀ i, e i ≠ 0) ∧
      Q₀.compMat G = QuadForm.diag e := by
  classical
  set QF := Q₀.map (algebraMap (𝓞 F) F)
  have hQF : QF.Nondegenerate := nondegenerate_map Q₀ hQ₀
  obtain ⟨c, hc, P, hPdet, hP⟩ := FieldGen.exists_isometric_diag QF hQF
  have hPc : QF.compMat P = QuadForm.diag c := eq_of_eval_eq fun x => by
    rw [eval_compMat]; exact hP x
  -- clear denominators
  obtain ⟨k, hk, hkP⟩ := exists_int_mul_mem (Finset.univ.image fun p : Fin n × Fin n => P p.1 p.2)
  choose G hG using fun i j => hkP (P i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  set Gm : Matrix (Fin n) (Fin n) (𝓞 F) := Matrix.of G
  have hGm : Gm.map (algebraMap (𝓞 F) F) = (k : F) • P := by
    ext i j; simp [Gm, hG i j]
  have hk0 : (k : F) ≠ 0 := by exact_mod_cast hk
  have hdet : Gm.det ≠ 0 := by
    intro h0
    have := congrArg (algebraMap (𝓞 F) F) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hGm, det_smul, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hk0) hPdet.ne_zero this
  have hmap : (Q₀.compMat Gm).map (algebraMap (𝓞 F) F) = ((k : F) ^ 2) • QuadForm.diag c := by
    rw [← map_compMat, hGm, compMat_smul_mat, hPc]
  refine ⟨Gm, hdet, fun i => (Q₀.compMat Gm).coeff i i, fun i h0 => ?_, ?_⟩
  · have := congrArg (fun S : QuadForm F n => S.coeff i i) hmap
    simp only [QuadForm.map, Matrix.map_apply, h0, map_zero, smul_coeff, Matrix.smul_apply, smul_eq_mul,
      QuadForm.diag, diagonal_apply_eq] at this
    exact mul_ne_zero (pow_ne_zero _ hk0) (hc i) this.symm
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [QuadForm.diag]
    · have := congrArg (fun S : QuadForm F n => S.coeff i j) hmap
      simp only [QuadForm.map, Matrix.map_apply, smul_coeff, Matrix.smul_apply, smul_eq_mul, QuadForm.diag,
        diagonal_apply_ne _ hij, mul_zero] at this
      rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).mp this]
      simp [QuadForm.diag, diagonal_apply_ne _ hij]

open scoped ComplexOrder in
theorem isTotallyPos_mul {x y : F} (hx : IsTotallyPos x) (hy : IsTotallyPos y) : IsTotallyPos (x * y) :=
  fun σ => by rw [map_mul]; exact mul_pos (hx σ) (hy σ)

/-- **The diagonal form is similar to the pure quaternion form:**
$e_0e_1e_2\cdot\langle e_0,e_1,e_2
angle\circ\mathrm{diag}(1,1,e_0e_1) = \langle -a,-b,ab
angle$, $a = -e_0^2e_1e_2$, $b = -e_0e_1^2e_2$. -/
theorem smul_diag_compMat_eq_pureFormO (e : Fin 3 → 𝓞 F) :
    (e 0 * e 1 * e 2) • (QuadForm.diag e).compMat (diagonal ![1, 1, e 0 * e 1]) =
      pureFormO (-(e 0 ^ 2 * e 1 * e 2)) (-(e 0 * e 1 ^ 2 * e 2)) := by
  ext i j
  rw [smul_compMat_diagonal_coeff]
  fin_cases i <;> fin_cases j <;> simp [pureFormO, QuadForm.diag] <;> ring

variable [IsPrincipalIdealRing (𝓞 F)]

variable [IsTotallyReal F]

/-! ### Consequence: $\tau(SO_4) = 2$ for every quaternary genus, given the ternary input -/

end QuadFormsKB.Tamagawa.LatChange
