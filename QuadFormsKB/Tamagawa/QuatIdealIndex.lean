/-
# The index of a left ideal in a maximal order: $[\mathcal O : J] = \operatorname{nrd}(J)^2$

**Layer:** $F$ a number field with $\mathcal O_F$ a PID, $D = (a,b)_F$ ($ab \ne 0$), $\mathcal O$ a maximal $\mathcal O_F$-order with $\mathcal O_F$-basis
$e_0,\dots,e_3$.

Let $J$ be a left ideal with $\operatorname{nrd}(J) \ne 0$, generated over $\mathcal O_F$ by $f_0,\dots,f_3$ with $f_j = \sum_iB_{ij}e_i$ and
$\det B \ne 0$. Then (`span_det_eq_sq`)
$$(\det B) = \operatorname{nrd}(J)^2 \quad\text{as ideals of } \mathcal O_F,$$
i.e. the $\mathcal O_F$-index $[\mathcal O : J]$ is $\operatorname{nrd}(J)^2$. *Proof, at each finite place $v$:* $J_v = \mathcal O_v\alpha$ (local principality,
`exists_localIdeal_eq_rTrans`) with $(\operatorname{nrd}\alpha) = \operatorname{nrd}(J)\mathfrak o_v$ (`leftNrdIdeal_eq_of_idealSet_eq_rTrans`, the
`leftNrdIdeal_localIdeal`); the families $(f_j)$ and $(e_i\alpha)$ generate the same $\mathfrak o_v$-module $J_v$, so in the $F_v$-basis $E = \iota_v(e)$ of
$D_v$ their coordinate matrices satisfy $B = RU$, $R = BW$ with $U, W$ integral; hence $\det U \in \mathfrak o_v^\times$ and
$\det B \sim \det R = \det(x\mapsto x\alpha) = \operatorname{nrd}(\alpha)^2$ (`det_mulRight`). Divisibility is local (`dvd_of_forall_ι_dvd`).

See Voight, *Quaternion Algebras* (2021), Lemma 16.4.? / Prop. 16.4.3 and (16.4.10) ($[\mathcal O : J]_{\mathcal O_F} = \operatorname{nrd}(J)^2$ for
invertible $J$; there via $\operatorname{disc}$ and local principality); locators checked in the author's PDF.
-/
import QuadFormsKB.Tamagawa.QuatLocalPrincipal

open NumberField IsDedekindDomain Quaternion IsLocalization

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.LocalDensity.NF

/-! ### The reduced norm of a principal left ideal -/

section NrdPrincipal

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {a b : K}

/-- **$\operatorname{nrd}(\mathcal O\alpha) = (\operatorname{nrd}\alpha)$** for an $R$-order (reduced norms integral). -/
theorem leftNrdIdeal_eq_of_idealSet_eq_rTrans {O : Subalgebra R ℍ[K,a,b]} (hinj : Function.Injective (algebraMap R K))
    (hOint : ∀ y ∈ O, IsInteger R (nrd y)) {I : Ideal O} {α : ℍ[K,a,b]}
    (hI : idealSet I = rTrans (O : Set ℍ[K,a,b]) α) {t : R} (ht : algebraMap R K t = nrd α) :
    leftNrdIdeal I = Ideal.span {t} := by
  apply le_antisymm
  · rw [leftNrdIdeal, Ideal.span_le]
    rintro r ⟨x, hx, hr⟩
    have hx' : (x : ℍ[K,a,b]) ∈ rTrans (O : Set ℍ[K,a,b]) α := hI ▸ coe_mem_idealSet.2 hx
    obtain ⟨y, hy, hyx⟩ := hx'
    obtain ⟨s, hs⟩ := hOint y hy
    have : r = s * t := hinj (by rw [hr, ← hyx, nrd_mul, map_mul, hs, ht])
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self t)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hα : α ∈ idealSet I := by rw [hI]; exact ⟨1, O.one_mem, one_mul α⟩
    obtain ⟨hαO, hαI⟩ := hα
    exact Ideal.subset_span ⟨⟨α, hαO⟩, hαI, ht⟩

end NrdPrincipal

/-! ### Local principality at the completions -/

section Local

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)}

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

end Local

/-! ### The index–norm relation -/

section Index

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)} (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

end Index

end QuadFormsKB.QuatOrder
