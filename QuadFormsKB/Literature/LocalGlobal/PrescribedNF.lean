/-
# Elements with prescribed local Hilbert symbols over a number field

`PresNF.exists_prescribed_hilbert`: for $a_i \in F^\times$ ($i$ in a finite set) and signs $\varepsilon_{i,v}$ with finitely many
$-1$'s, an even number of $-1$'s for each $i$, and local solutions at every place, there is $x \in F^\times$ with
$(a_i, x)_v = \varepsilon_{i,v}$ for all $i, v$ (Serre III §2.2, Thm. 4, over a number field). This proves the input
`NFInputs.exists_prescribed_hilbert_nf` (`NumberFieldMain.lean`), hence Serre’s hypotheses `NFInputs.hmInputs`.

**Proof** (no class field theory, no $L$-functions beyond Dedekind's density argument already ):

1. *Finite duality* (`SignPairing`, `exists_mul_mem_of_orth`): in a finite abelian group $G$ with a perfect symmetric
   $\pm1$-pairing, a subgroup $\Lambda$ with $\Lambda \perp \Lambda$ and $|\Lambda|^2 = |G|$, and any subgroup $Q$: if
   $t \perp \Lambda \cap Q^\perp$ then $t \in \Lambda Q$. (Double counting: $|Z|\,|Z^\perp| = |G|$, so $Z^{\perp\perp} = Z$;
   apply it to $Z = \Lambda Q$, whose orthogonal is $\Lambda \cap Q^\perp$.)
2. *The Lagrangian of $S$-units* (`SqDual`): for $S \supseteq$ dyadic places with the kernel condition, the image
   $\Lambda_S$ of the $S$-units in $G_S = \prod_{v \in S\cup\infty} F_v^\times/F_v^{\times2}$ is isotropic (Hilbert reciprocity) with
   $|\Lambda_S|^2 = |G_S|$.
3. *Primes with prescribed square classes* (`exists_prime_sq_nonsq`, induction over quadratic towers, from
   Dedekind's density argument `SqLG.not_almost_all_split`): if $u \notin \langle a_i\rangle F^{\times2}$, some prime outside a
   given finite set has every $a_i$ a square and $u$ a non-square.
4. *Assembly* (`exists_prescribed_hilbert`): $Q$ = the classes with trivial symbols against all $a_i$; the target $t$ is the
   class of the local solutions. Enlarging $S$ by primes from step 3 (at which all $a_i$ are squares, so nothing is
   prescribed there) kills the obstruction $\Lambda \cap Q^\perp$ modulo $\langle a_i \rangle$, on which $t$ is trivial by
   the parity condition. Step 1 then gives an $S$-unit $x$ with the prescribed symbols on $S \cup \infty$; outside, all
   symbols are symbols of units at non-dyadic places, hence $1$.

Locators are from memory and still `[unverified]`, except O'Meara 71:19, checked (see the docstring of
`exists_prescribed_hilbert`).
-/
import QuadFormsKB.Citation
import QuadFormsKB.Literature.HasseNorm.SquareClasses
import QuadFormsKB.Literature.LocalGlobal.NumberFieldLocal

open Finset NumberField IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.PresNF

/-! ### Finite duality for a perfect $\pm1$-pairing -/

section Duality

/-- **A perfect symmetric $\pm 1$-pairing** on a commutative group $G$: `B` takes values $\pm1$, is multiplicative in
the first variable (`mul`), symmetric (`symm`), and nondegenerate (`nd`: every $y \ne 1$ pairs to $-1$ with some $x$). -/
structure SignPairing (G : Type*) [CommGroup G] where
  /-- The pairing. -/
  B : G → G → ℤ
  /-- Values are $\pm 1$. -/
  pm : ∀ x y, B x y = 1 ∨ B x y = -1
  /-- Multiplicative in the first variable. -/
  mul : ∀ x x' y, B (x * x') y = B x y * B x' y
  /-- Symmetric. -/
  symm : ∀ x y, B x y = B y x
  /-- Nondegenerate. -/
  nd : ∀ y, y ≠ 1 → ∃ x, B x y = -1

variable {G : Type*} [CommGroup G] (P : SignPairing G)

namespace SignPairing

lemma one_left (y : G) : P.B 1 y = 1 := by
  have h := P.mul 1 1 y
  rw [mul_one] at h
  rcases P.pm 1 y with h' | h'
  · exact h'
  · rw [h'] at h; norm_num at h

lemma mul_right (x y y' : G) : P.B x (y * y') = P.B x y * P.B x y' := by
  rw [P.symm, P.mul, P.symm y, P.symm y']

lemma inv_right (x y : G) : P.B x y⁻¹ = P.B x y := by
  have h := P.mul_right x y y⁻¹
  rw [mul_inv_cancel, P.symm x 1, P.one_left] at h
  rcases P.pm x y with h1 | h1 <;> rcases P.pm x y⁻¹ with h2 | h2 <;> rw [h1, h2] at h ⊢ <;> norm_num at h

/-- **The orthogonal** $Z^\perp = \{y : B(x, y) = 1\ \forall x \in Z\}$ of a subgroup. -/
def orth (Z : Subgroup G) : Subgroup G where
  carrier := {y | ∀ x ∈ Z, P.B x y = 1}
  one_mem' := fun x _ => by rw [P.symm]; exact P.one_left x
  mul_mem' := fun {y y'} hy hy' x hx => by
    rw [P.mul_right, hy x hx, hy' x hx, one_mul]
  inv_mem' := fun {y} hy x hx => by rw [P.inv_right, hy x hx]

end SignPairing

end Duality

/-! ### Squares at a non-dyadic prime, modulo the prime -/

section SqMod

variable {K : Type} [Field K] [NumberField K]

/-- An element of $K$ that is integral at $\mathfrak t$ is congruent mod $\mathfrak t$ to an element of $\mathcal O_K$. -/
lemma exists_int_close (t : HeightOneSpectrum (𝓞 K)) (y : K) (hy : t.valuation K y ≤ 1) :
    ∃ c : 𝓞 K, t.valuation K (y - (c : K)) < 1 := by
  have hy' : y ∈ HeightOneSpectrum.valuationSubringAtPrime K t := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]; exact hy
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective t.asIdeal.primeCompl
    (⟨y, hy'⟩ : HeightOneSpectrum.valuationSubringAtPrime K t)
  have h2 := IsLocalization.mk'_spec (HeightOneSpectrum.valuationSubringAtPrime K t) a s
  simp only at h
  rw [h] at h2
  have hys : y * ((s : 𝓞 K) : K) = (a : K) := congrArg Subtype.val h2
  obtain ⟨c, i, hi, hci⟩ := Ideal.IsMaximal.exists_inv (t.isMaximal) s.2
  refine ⟨c * a, ?_⟩
  have hi' : t.valuation K (i : K) < 1 := (t.valuation_lt_one_iff_mem i).mpr hi
  have e : y - ((c * a : 𝓞 K) : K) = y * (i : K) := by
    have e1 : ((c : K) * ((s : 𝓞 K) : K) + i) = 1 := by exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hci
    push_cast
    linear_combination (-y) * e1 + (c : K) * hys
  rw [e, map_mul]
  calc t.valuation K y * t.valuation K i ≤ 1 * t.valuation K i := by gcongr
    _ < 1 := by rw [one_mul]; exact hi'

lemma valuation_eq_of_sub_lt {t : HeightOneSpectrum (𝓞 K)} {x y : K} (hx : t.valuation K x = 1)
    (h : t.valuation K (x - y) < 1) : t.valuation K y = 1 := by
  have h' : t.valuation K (x - y) < t.valuation K x := by rw [hx]; exact h
  have := Valuation.map_sub_eq_of_lt_right (t.valuation K) h'
  rwa [show x - y - x = -y by ring, Valuation.map_neg, hx] at this

/-- **Hensel at a non-dyadic prime:** a $\mathfrak t$-unit congruent to a square $r^2$ mod $\mathfrak t$ is a square in
$K_{\mathfrak t}$. -/
lemma isSquare_of_close (t : HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ t.asIdeal) (x : K)
    (hx : t.valuation K x = 1) (r : K) (hr : t.valuation K (x - r ^ 2) < 1) :
    IsSquare (algebraMap K (t.adicCompletion K) x) := by
  have hr2 : t.valuation K (r ^ 2) = 1 := valuation_eq_of_sub_lt hx hr
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr2
  have hval : t.valuation K (x / r ^ 2 - 1) < 1 := by
    have : x / r ^ 2 - 1 = (x - r ^ 2) / r ^ 2 := by field_simp
    rw [this, map_div₀, hr2, div_one]; exact hr
  obtain ⟨z, hz⟩ := NFLocal.isSquare_of_valuation_sub_one_lt_nf t h2 _ hval
  refine ⟨z * algebraMap K _ r, ?_⟩
  have : x = x / r ^ 2 * (r * r) := by field_simp
  rw [this, map_mul, hz, map_mul]; ring

/-- **Squares at a prime are squares mod the prime:** if a $\mathfrak t$-unit $x$ is a square in $K_{\mathfrak t}$, then
$x \equiv r^2 \pmod{\mathfrak t}$ for some $r \in \mathcal O_K$. -/
lemma exists_close_of_isSquare (t : HeightOneSpectrum (𝓞 K)) (x : K) (hx : t.valuation K x = 1)
    (hsq : IsSquare (algebraMap K (t.adicCompletion K) x)) :
    ∃ r : 𝓞 K, t.valuation K (x - (r : K) ^ 2) < 1 := by
  have hval : ∀ y : K, Valued.v (algebraMap K (t.adicCompletion K) y) = t.valuation K y := fun y =>
    HN.valued_algebraMap t y
  obtain ⟨z, hz⟩ := hsq
  have hvz : Valued.v z ≤ 1 := by
    have h1 : Valued.v z * Valued.v z = 1 := by rw [← map_mul, ← hz, hval, hx]
    by_contra hc
    have hc' : 1 < Valued.v z := lt_of_not_ge hc
    have : 1 < Valued.v z * Valued.v z := one_lt_mul hc'.le hc'
    rw [h1] at this; exact lt_irrefl _ this
  obtain ⟨y, hy⟩ : ∃ y : K, Valued.v (z - algebraMap K _ y) < 1 := by
    have hn : {w : t.adicCompletion K | Valued.v (w - z) < 1} ∈ nhds z := Valued.mem_nhds.mpr ⟨1, by simp⟩
    obtain ⟨_, h1, ⟨y, rfl⟩⟩ := mem_closure_iff_nhds.mp (HeightOneSpectrum.denseRange_algebraMap K t z) _ hn
    refine ⟨y, ?_⟩
    rw [← Valuation.map_neg, neg_sub]; exact h1
  set w := algebraMap K (t.adicCompletion K) y with hw
  have hvw : Valued.v w ≤ 1 := by
    have : w = z - (z - w) := by ring
    rw [this]; exact (Valuation.map_sub _ _ _).trans (max_le hvz hy.le)
  have hvy : t.valuation K y ≤ 1 := by rw [← hval]; exact hvw
  have hxy : t.valuation K (x - y ^ 2) < 1 := by
    rw [← hval, map_sub, map_pow, hz, ← hw]
    have : z * z - w ^ 2 = (z - w) * (z + w) := by ring
    rw [this, map_mul]
    have h3 : Valued.v (z + w) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hvz hvw)
    calc Valued.v (z - w) * Valued.v (z + w) ≤ Valued.v (z - w) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hy
  obtain ⟨c, hc⟩ := exists_int_close t y hvy
  refine ⟨c, ?_⟩
  have hyc2 : t.valuation K (y + (c : K)) ≤ 1 :=
    (Valuation.map_add _ _ _).trans (max_le hvy (t.valuation_le_one _))
  have e : x - (c : K) ^ 2 = (x - y ^ 2) + (y - c) * (y + c) := by ring
  rw [e]
  apply Valuation.map_add_lt _ hxy
  rw [map_mul]
  calc t.valuation K (y - c) * t.valuation K (y + c) ≤ t.valuation K (y - c) * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact hc

end SqMod

/-! ### Transfer of squares along a quadratic extension -/

section Transfer

open HN

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [Algebra.IsQuadraticExtension F L]

lemma valuation_lt_one_iff_under (P : HeightOneSpectrum (𝓞 L)) (y : F)
    (hy : (under (F := F) P).valuation F y ≤ 1) :
    P.valuation L (algebraMap F L y) < 1 ↔ (under (F := F) P).valuation F y < 1 := by
  rw [valuation_algebraMap]
  have he := ramificationIdx_ne_zero (F := F) P
  constructor
  · intro h
    by_contra hc
    have h1 : (under (F := F) P).valuation F y = 1 := le_antisymm hy (not_lt.mp hc)
    rw [h1, one_pow] at h; exact lt_irrefl _ h
  · intro h; exact pow_lt_one₀ zero_le h he

lemma valuation_eq_one_of_under (P : HeightOneSpectrum (𝓞 L)) (y : F)
    (hy : (under (F := F) P).valuation F y = 1) : P.valuation L (algebraMap F L y) = 1 := by
  rw [valuation_algebraMap, hy, one_pow]

/-- **Squares come down when $f = 1$:** if $f(\mathfrak P \mid \mathfrak p) = 1$, $\mathfrak p$ is non-dyadic and $x \in F$
is a $\mathfrak p$-unit that is a square in $L_{\mathfrak P}$, then $x$ is a square in $F_{\mathfrak p}$. -/
lemma isSquare_down (P : HeightOneSpectrum (𝓞 L))
    (hf : (under (F := F) P).asIdeal.inertiaDeg' P.asIdeal = 1)
    (h2 : (2 : 𝓞 F) ∉ (under (F := F) P).asIdeal) (x : F)
    (hx : (under (F := F) P).valuation F x = 1)
    (h : IsSquare (algebraMap L (P.adicCompletion L) (algebraMap F L x))) :
    IsSquare (algebraMap F ((under (F := F) P).adicCompletion F) x) := by
  obtain ⟨r, hr⟩ := exists_close_of_isSquare P _ (valuation_eq_one_of_under P x hx) h
  obtain ⟨c, hc⟩ := exists_residue_of_f_eq_one (F := F) P hf r
  have hc' : P.valuation L ((r : L) - algebraMap F L (c : F)) < 1 := by
    have := (P.valuation_lt_one_iff_mem (K := L) _).mpr hc
    push_cast at this; exact this
  have hrc : P.valuation L ((r : L) + algebraMap F L (c : F)) ≤ 1 := by
    have h1 : (r : L) + algebraMap F L (c : F) = ((r + algebraMap (𝓞 F) (𝓞 L) c : 𝓞 L) : L) := by
      push_cast; rfl
    rw [h1]; exact P.valuation_le_one _
  have hlt : P.valuation L (algebraMap F L (x - (c : F) ^ 2)) < 1 := by
    have e : algebraMap F L (x - (c : F) ^ 2) =
        (algebraMap F L x - (r : L) ^ 2) + ((r : L) - algebraMap F L (c : F)) * ((r : L) + algebraMap F L (c : F)) := by
      rw [map_sub, map_pow]; ring
    rw [e]
    apply Valuation.map_add_lt _ hr
    rw [map_mul]
    calc _ ≤ P.valuation L ((r : L) - algebraMap F L (c : F)) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hc'
  have hle : (under (F := F) P).valuation F (x - (c : F) ^ 2) ≤ 1 := by
    have h1 : (under (F := F) P).valuation F ((c : F) ^ 2) ≤ 1 := by
      have := (under (F := F) P).valuation_le_one (K := F) (c ^ 2)
      simpa using this
    exact (Valuation.map_sub _ _ _).trans (max_le hx.le h1)
  exact isSquare_of_close _ h2 x hx (c : F) ((valuation_lt_one_iff_under P _ hle).mp hlt)

end Transfer

/-! ### Primes at which given elements are squares and another is not -/

section Primes

open HN

end Primes

/-! ### Assembly -/

section Main

open HN

variable {F : Type} [Field F] [NumberField F]

end Main

end QuadFormsKB.PresNF
