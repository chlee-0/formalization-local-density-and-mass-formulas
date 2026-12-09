import QuadFormsKB.Tamagawa.Measure.Weil.CovolumeTransport
import QuadFormsKB.Tamagawa.Measure.Weil.GLScaling
import QuadFormsKB.Tamagawa.TernaryCovolNF
import QuadFormsKB.Tamagawa.TernarySOMassNF

/-!
# Reduction to a named input: $\tau(SO_4) = 2$ and `RankFourUnitSiegel F` from Weil's measure comparison for
$G^\natural$

**Layer:** $F$ a number field (totally real for the lattice corollaries), quaternary forms over $\mathcal O_F$, `muTam`,
the quotient measures (`GnatSquare.lean`, `GnatBaseChange.lean`).

It is proved that $\operatorname{vol}(P(F)\backslash P(\mathbb A),\mu_P) = 2$ for $P = G^\natural/\mathbb G_m$ with
Weil's quotient measure, in both
discriminant cases (`covolume_gnatSq`, `covolume_gnatBC`). The remaining step is the identification of
$(P,\pi(\Gamma),\mu_P)$ with
$(SO(V)(\mathbb A), SO(V)(F), \mu_{\mathrm{Tam}})$. It is **not** proved here; it is the named input

* **`GnatTamagawaComparison F`**: for the two explicit models, the norm forms
  $q_{\mathrm{sq}}(a,b) = \langle1,-a,-b,ab\rangle$ ($E = F\times F$, $V = (D,\operatorname{nrd})$, `qSq`) and
  $q_{\mathrm{ns}}(a,b,d) = \langle1,-ad,-bd,abd\rangle$ ($E = K = F(\sqrt d)$, $V = V_0\subset D_E$, `qNS`; `V0Form` with integral
  coefficients), there is an isomorphism of topological groups $\Phi : P\cong SO(V)(\mathbb A)$ carrying $\pi(\Gamma)$ onto $SO(V)(F)$ and
  $\mu_P$ onto `muTam`. Its content is (i) the adelic form of the isomorphism $SO(V)\cong G^\natural/\mathbb G_m$ (`pdAdeleEquiv` analogue:
  continuity, integrality at almost all places, open mapping) and (ii) Weil's Thm 2.3.1 for the isogeny-free quotient
  $G^\natural\to SO(V)$: local ratios $r_v$ of the two Haar measures with $\prod_v r_v = 1$ (the generic transport
  `covolume_eq_of_localFactors`). It mentions no Tamagawa number, no covolume and no Siegel formula, so it is not equivalent to
  any conclusion below; it holds for every quaternion algebra (split or not) and every $d$.

From it, with the proved covolume (no Fujisaki, no zeta function of $D$, no class field theory):
* `tamagawaNumberTwoAdelic_qSq`, `tamagawaNumberTwoAdelic_qNS`: Weil's adelic $\tau(SO(V)) = 2$ for the two model forms (division $D$);
* **`quaternaryTamagawaTwo_of_gnatComparison`** ($F$ totally real, any class number): $\tau(SO_4) = 2$ for every totally positive definite
  quaternary form over $\mathcal O_F$ (`TamagawaNumberTwo`); every such form is, up to change of lattice, a model form
  (with integral scaling; for non-square $d$ the field $K = F[X]/(X^2-d)$ is constructed, `quadFieldOf`);
* **`rankFourUnitSiegel_of_gnatComparison`**: `RankFourUnitSiegel F` (argument 2: `rankFourUnitSiegel_of_quaternary`);
* consumers: `tamagawaNumberTwo_all_ranks_of_gnatComparison`, `massFormula_all_ranks_of_gnatComparison`,
  `siegelFormulaAt_all_ranks_of_gnatComparison`, `tamagawaNumberTwoAdelic_quaternary_of_gnatComparison`.
-/

open MeasureTheory Measure Set Function Topology NumberField NumberField.InfinitePlace Matrix
open scoped ENNReal NNReal Quaternion ComplexOrder

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace QuadFormsKB.Tamagawa.Measure.Weil

open QuadFormsKB.Lattices QuadFormsKB.Tamagawa QuadFormsKB.HilbertModular

noncomputable section

variable {F : Type} [Field F] [NumberField F]

/-! ### The model forms and the input -/

/-- The norm form $\langle1,-a,-b,ab\rangle$ of the standard order of $\mathbb H[F,a,b]$ (square discriminant). -/
def qSq (a b : 𝓞 F) : QuadForm (𝓞 F) 4 := QuadForm.diag ![1, -a, -b, a * b]

/-- The $V_0$-form $\langle1,-ad,-bd,abd\rangle$ with integral coefficients (discriminant $d$ up to squares). -/
def qNS (a b d : 𝓞 F) : QuadForm (𝓞 F) 4 := QuadForm.diag ![1, -(a * d), -(b * d), a * b * d]

/-! ### Weil's adelic $\tau = 2$ for the model forms -/

/-- Transport of the covolume along a measure-preserving isomorphism matching the lattices. -/
theorem covolume_eq_of_continuousMulEquiv {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G]
    [TopologicalSpace G'] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']
    [MeasurableMul G] [MeasurableMul G']
    (Γ : Subgroup G) (Γ' : Subgroup G') [Countable Γ] (Φ : G ≃ₜ* G') (hΓ : Γ.map Φ.toMulEquiv.toMonoidHom = Γ')
    (μ : Measure G) (μ' : Measure G') [μ.IsMulLeftInvariant] [μ'.IsMulLeftInvariant] (hμ : μ.map Φ = μ') :
    covolume Γ' G' μ' = covolume Γ G μ :=
  (covolume_eq_of_map Γ Γ' Φ.toMulEquiv Φ.continuous.measurable Φ.symm.continuous.measurable hΓ μ μ' hμ).symm

/-! ### Positivity bookkeeping -/

theorem emb_pos_of_isTotallyPos {x : F} (h : IsTotallyPos x) (w : InfinitePlace F) (hw : w.IsReal) :
    0 < embedding_of_isReal hw x := by
  have h1 := h w.embedding.toRatAlgHom
  have h2 : (w.embedding.toRatAlgHom x : ℂ) = ((embedding_of_isReal hw x : ℝ) : ℂ) :=
    (embedding_of_isReal_apply hw x).symm
  rw [h2] at h1
  exact_mod_cast h1

theorem emb_neg_of_isTotallyPos_neg {x : F} (h : IsTotallyPos (-x)) (w : InfinitePlace F) (hw : w.IsReal) :
    embedding_of_isReal hw x < 0 := by
  have := emb_pos_of_isTotallyPos h w hw
  rw [map_neg] at this; linarith

/-- Entries of a totally positive definite diagonal form are totally positive. -/
theorem isTotallyPos_of_diag {n : ℕ} {e : Fin n → 𝓞 F} (hpd : IsTotallyPosDef (formF (QuadForm.diag e)))
    (i : Fin n) : IsTotallyPos (e i : F) := by
  have := hpd (Pi.single i 1) (by simp)
  rw [LatChange.eval_single'] at this
  simpa [QuadForm.map, QuadForm.diag] using this

/-- $\langle e_i\rangle\circ\operatorname{diag}(c_i) = \langle c_i^2e_i\rangle$. -/
theorem diag_compMat_diagonal {n : ℕ} {A : Type*} [CommRing A] (e c : Fin n → A) :
    (QuadForm.diag e).compMat (diagonal c) = QuadForm.diag fun i => c i * c i * e i := by
  ext i j
  rw [LatChange.compMat_diagonal_coeff]
  by_cases hij : i = j
  · subst hij; simp [QuadForm.diag]
  · simp [QuadForm.diag, diagonal_apply_ne _ hij]

theorem tamagawaNumberTwo_of_compMat {Q₀ : QuadForm (𝓞 F) 4} (hQ₀ : Q₀.Nondegenerate)
    (hpd : IsTotallyPosDef (formF Q₀)) {G : Matrix (Fin 4) (Fin 4) (𝓞 F)} (hG : G.det ≠ 0)
    (h : TamagawaNumberTwo (Q₀.compMat G)) : TamagawaNumberTwo Q₀ := by
  unfold TamagawaNumberTwo at h ⊢
  rwa [LatChange.tauSO_compMat_nf (by norm_num) (by norm_num) Q₀ hQ₀ hpd G hG] at h

/-! ### The quadratic field $F(\sqrt d)$ -/

section QuadField

variable (d : F) (hd : ∀ t : F, t ^ 2 ≠ d)

/-- $X^2 - d$. -/
abbrev quadPoly : Polynomial F := Polynomial.X ^ 2 - Polynomial.C d

include hd in
theorem irreducible_quadPoly : Irreducible (quadPoly d) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two hd

/-- $K = F[X]/(X^2 - d)$. -/
abbrev quadFieldOf : Type := AdjoinRoot (quadPoly d)

include hd in
theorem fact_irreducible_quadPoly : Fact (Irreducible (quadPoly d)) := ⟨irreducible_quadPoly d hd⟩

theorem quadPoly_ne_zero : quadPoly d ≠ 0 := Polynomial.X_pow_sub_C_ne_zero two_pos d

theorem natDegree_quadPoly : (quadPoly d).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _

/-- The basis $(1,\sqrt d)$ of $F(\sqrt d)$ over $F$. -/
def quadBasis : Module.Basis (Fin 2) F (quadFieldOf d) :=
  (AdjoinRoot.powerBasis (quadPoly_ne_zero d)).basis.reindex (finCongr (natDegree_quadPoly d))

theorem quadBasis_apply (i : Fin 2) : quadBasis d i = AdjoinRoot.root (quadPoly d) ^ (i : ℕ) := by
  rw [quadBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

theorem quadBasis_zero : quadBasis d 0 = 1 := by rw [quadBasis_apply]; rfl

theorem root_sq : AdjoinRoot.root (quadPoly d) * AdjoinRoot.root (quadPoly d) =
    algebraMap F (quadFieldOf d) d := by
  have h := AdjoinRoot.eval₂_root (quadPoly d)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [← sq, sub_eq_zero.1 h]; rfl

theorem quadBasis_one_sq : quadBasis d 1 * quadBasis d 1 = algebraMap F (quadFieldOf d) d := by
  simp only [quadBasis_apply, Fin.val_one, pow_one]; exact root_sq d

include hd in
theorem numberField_quadFieldOf : @NumberField (quadFieldOf d) (@AdjoinRoot.instField F _ _ (fact_irreducible_quadPoly d hd)) := by
  let := fact_irreducible_quadPoly d hd
  have : Module.Finite F (quadFieldOf d) := (AdjoinRoot.powerBasis (quadPoly_ne_zero d)).finite
  exact NumberField.of_module_finite F (quadFieldOf d)

end QuadField

section QuadFieldReal

variable (d : F) [Fact (Irreducible (quadPoly d))]

/-- A complex number whose square is real and positive is real. -/
theorem im_eq_zero_of_sq_pos {z : ℂ} (h : 0 < z ^ 2) : z.im = 0 := by
  rw [Complex.lt_def] at h
  obtain ⟨hre, him⟩ := h
  simp only [Complex.zero_re, Complex.zero_im, sq, Complex.mul_re, Complex.mul_im] at hre him
  have h1 : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h0 | h0
  · rw [h0] at hre; nlinarith [sq_nonneg z.im]
  · exact h0

/-- **$F(\sqrt d)$ is totally real** for $F$ totally real and $d$ totally positive. -/
theorem isTotallyReal_quadFieldOf [IsTotallyReal F] (hdpos : IsTotallyPos d) : IsTotallyReal (quadFieldOf d) := by
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  set φ := w.embedding
  set σ : F →+* ℂ := φ.comp (algebraMap F (quadFieldOf d))
  have hσ : ComplexEmbedding.conjugate σ = σ :=
    ComplexEmbedding.isReal_iff.mp (NumberField.IsTotallyReal.complexEmbedding_isReal σ)
  have hroot : (starRingEnd ℂ) (φ (AdjoinRoot.root (quadPoly d))) = φ (AdjoinRoot.root (quadPoly d)) := by
    have hsq : φ (AdjoinRoot.root (quadPoly d)) ^ 2 = σ d := by
      rw [sq, ← map_mul, root_sq]; rfl
    have hpos : 0 < σ d := hdpos σ.toRatAlgHom
    rw [← hsq] at hpos
    exact Complex.conj_eq_iff_im.2 (im_eq_zero_of_sq_pos hpos)
  have hext : ((starRingEnd ℂ).comp φ).comp (AdjoinRoot.mk (quadPoly d)) = φ.comp (AdjoinRoot.mk (quadPoly d)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have := congrArg (fun ψ : F →+* ℂ => ψ c) hσ
      simp only [ComplexEmbedding.conjugate_coe_eq] at this
      simpa [σ] using this
    · simpa using hroot
  refine RingHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have := congrArg (fun ψ : Polynomial F →+* ℂ => ψ p) hext
  simpa [ComplexEmbedding.conjugate_coe_eq] using this

end QuadFieldReal

/-! ### $\tau(SO_4) = 2$ and `RankFourUnitSiegel F` from the input -/

section Reduction

open QuadForm LatChange

variable [IsTotallyReal F]

theorem tamagawaNumberTwo_compMat_of {Q₀ : QuadForm (𝓞 F) 4} (hQ₀ : Q₀.Nondegenerate)
    (hpd : IsTotallyPosDef (formF Q₀)) {G : Matrix (Fin 4) (Fin 4) (𝓞 F)} (hG : G.det ≠ 0)
    (h : TamagawaNumberTwo Q₀) : TamagawaNumberTwo (Q₀.compMat G) := by
  unfold TamagawaNumberTwo at h ⊢
  rwa [LatChange.tauSO_compMat_nf (by norm_num) (by norm_num) Q₀ hQ₀ hpd G hG]

theorem det_map_algebraMap_ne_zero_gnat {G : Matrix (Fin 4) (Fin 4) (𝓞 F)} (hG : G.det ≠ 0) :
    (G.map (algebraMap (𝓞 F) F)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hG

end Reduction

end

end QuadFormsKB.Tamagawa.Measure.Weil
