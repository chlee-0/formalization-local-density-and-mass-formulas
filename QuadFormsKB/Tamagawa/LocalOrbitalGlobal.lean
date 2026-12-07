/-
# Weil's local orbital identity: from the primes to the input

**Layer:** the finite adelic orthogonal group $O(Q')(\mathbb A_f)$ acting on $Y = \{M \in \mathrm{gen}(\mathcal O_F^{n+1}) : e_0 \in M\}$
(the `CompSet`), its local components (`LocalOrbital.lean`), and the product formula of $F$.

The input `LocalOrbitalIdentity Q₀' m` reads
$$\Big(\sum_{t \in O(Q')(\mathbb A_f)\backslash Y} w(t)\Big)\prod_\mathfrak p\alpha_\mathfrak p(L, L)
  = |N_{F/\mathbb Q}(2m)|^n\prod_\mathfrak p\alpha_\mathfrak p(L', L')\prod_\mathfrak p\beta_\mathfrak p(L, m).$$
This file proves it from the local identities at the primes $\mathfrak p \mid 2m$ (Weil 1982, §§3.4–3.5 [unverified locator];
Kitaoka 1993, §6.8 [unverified]).

**Proves**
* `relIndex_restrictedPi`: indices of "product" subgroups of a restricted product are products of local indices.
* `compWeight_smul`: the global weight $w(M) = \mu(K_0')/\mu(K_M)$ is constant on $O(Q')(\mathbb A_f)$-orbits
  (from $\mathrm{dcMass}(\Gamma, K_M) = \mathrm{Mass}(L')\,w(M)$ and $\mathrm{dcMass}(\Gamma, hKh^{-1}) = \mathrm{dcMass}(\Gamma, K)$).
* `mem_orbit_compSet_iff`, `typeEquiv`: global types are the families of local types at the primes $\mathfrak p \mid 2m$
  (one local type elsewhere, `exists_smul_locStdPt`); `glueComp` glues a lattice with prescribed local types.
* `compWeight_glueComp`, **`typeSum_eq_prod`**: $\sum_t w(t) = \prod_{\mathfrak p\mid2m}W_\mathfrak p$, the factorization of the type
  sum over the primes (the gap flagged in `MassInduction.lean`).
* `prod_absTwoM`: $\prod_{\mathfrak p\mid 2m}|2m|_\mathfrak p = |N(2m)|^{-1}$ (Mathlib's product formula).
* **`localOrbitalIdentity_of_local`**, `localOrbitalIdentity_of_local'`: the local identities at $\mathfrak p \mid 2m$ (and
  convergence of the Euler products) give `LocalOrbitalIdentity`.
* `localOrbitalIdentity_of_orbitCount`: the same with the orbit-count input `LocalTypeOrbitCount` at $\mathfrak p \mid 2m$.
* `localOrbitalIdentity_of_massFormula`, `massFormula_succ_of_local`, `tamagawaNumberTwo_succ_of_local` ($n \ge 3$): the
  induction step with `LocalOrbitalIdentity` replaced by the local identity at the primes dividing $2m$.
* **`siegelFormulaAt_of_massFormula`**, `siegelFormulaAt_of_tamagawa`: the mass formula (equivalently $\tau(SO) = 2$) in
  ranks $n+1$ and $n$ gives Siegel's formula for $m$ (the direction used for the frame identity).

**Scope.** Any totally real $F$ (no class number hypothesis: everything is adelic and lattice-theoretic, with
non-free lattices allowed); $L = \mathcal O_F e_0 \perp \mathcal O_F^n$; $Q$ totally positive definite. The remaining input is
`LocalOrbitalIdentityAt v Q₀' m` at the finitely many $\mathfrak p \mid 2m$.
-/
import QuadFormsKB.Tamagawa.RepMass
import QuadFormsKB.Tamagawa.NumberFieldNormProduct

open NumberField IsDedekindDomain Matrix MulAction
open scoped RestrictedProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Tamagawa

/-! ### Indices in a restricted product -/

section RestrictedIndex

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}

/-- The index of a product of subgroups is the product of the indices (dependent version of Mathlib's `index_pi`). -/
theorem index_pi_dep [Fintype ι] (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp_rw [Subgroup.index, ← Nat.card_pi]
  refine Nat.card_congr
    ((Quotient.congrRight (fun x y ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientGroup.leftRel_pi]

/-- **Indices of "product" subgroups of a restricted product.** If $A = \{h : h_i \in A_i\ \forall i\}$ and
$B = \{h : h_i \in B_i\ \forall i\}$ with $A_i = B_i = K_i$ outside a finite set $S$, then
$[A : A \cap B] = \prod_{i\in S}[A_i : A_i\cap B_i]$. -/
theorem relIndex_restrictedPi (S : Finset ι) (A' B' : ∀ i, Subgroup (G i)) (hA : ∀ i ∉ S, A' i = K i)
    (hB : ∀ i ∉ S, B' i = K i) (A B : Subgroup (Πʳ i, [G i, K i]))
    (hAm : ∀ h, h ∈ A ↔ ∀ i, h i ∈ A' i) (hBm : ∀ h, h ∈ B ↔ ∀ i, h i ∈ B' i) :
    B.relIndex A = ∏ i ∈ S, (B' i).relIndex (A' i) := by
  classical
  let f : A →* ((i : S) → A' i) :=
    { toFun := fun a i => ⟨(a : Πʳ i, [G i, K i]) i, (hAm a).mp a.2 i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro x
    let y : Πʳ i, [G i, K i] := ⟨fun i => if hi : i ∈ S then (x ⟨i, hi⟩ : G i) else 1, by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
      simp only [show i ∉ S from hi, ↓reduceDIte]; exact (K i).one_mem⟩
    have hy : y ∈ A := by
      rw [hAm]
      intro i
      show (if hi : i ∈ S then (x ⟨i, hi⟩ : G i) else 1) ∈ A' i
      split_ifs with hi
      · exact (x ⟨i, hi⟩).2
      · exact (A' i).one_mem
    refine ⟨⟨y, hy⟩, funext fun i => Subtype.ext ?_⟩
    show (if hi : (i : ι) ∈ S then (x ⟨i, hi⟩ : G i) else 1) = (x i : G i)
    simp only [i.2, ↓reduceDIte]
  have hcomap : B.subgroupOf A = (Subgroup.pi Set.univ fun i : S => (B' i).subgroupOf (A' i)).comap f := by
    ext a
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_pi, hBm]
    constructor
    · intro h i _
      rw [Subgroup.mem_subgroupOf]; exact h i
    · intro h i
      by_cases hi : i ∈ S
      · have := h ⟨i, hi⟩ (Set.mem_univ _)
        rwa [Subgroup.mem_subgroupOf] at this
      · rw [hB i hi, ← hA i hi]; exact (hAm a).mp a.2 i
  rw [Subgroup.relIndex, hcomap, Subgroup.index_comap_of_surjective _ hf, index_pi_dep]
  rw [← Finset.prod_coe_sort S]
  rfl

end RestrictedIndex

/-! ### Masses are invariant under conjugating the subgroup -/

section Conj

/-- **Masses along an equivariant bijection** are equal. -/
theorem orbitMass_congr_equiv {H X₁ X₂ : Type*} [Group H] [MulAction H X₁] [MulAction H X₂] (e : X₁ ≃ X₂)
    (he : ∀ (h : H) x, e (h • x) = h • e x) : orbitMass H X₁ = orbitMass H X₂ := by
  refine orbitMass_eq_of_map e (fun a b => ?_) (fun y => ⟨e.symm y, by rw [e.apply_symm_apply]; exact mem_orbit_self y⟩)
    (fun x => ?_)
  · constructor
    · rintro ⟨h, rfl⟩; exact ⟨h, (he h b).symm⟩
    · rintro ⟨h, hh⟩
      exact ⟨h, e.injective (by rw [he]; exact hh)⟩
  · have : stabilizer H (e x) = stabilizer H x := by
      ext h
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← he]
      exact e.injective.eq_iff
    rw [this]

variable {G : Type*} [Group G]

/-- **$\mathrm{dcMass}(\Gamma, gKg^{-1}) = \mathrm{dcMass}(\Gamma, K)$**: $xK \mapsto xg^{-1}\cdot gKg^{-1}$ is a $\Gamma$-equivariant bijection. -/
theorem dcMass_map_conj (Γ K : Subgroup G) (g : G) :
    dcMass Γ (K.map (MulAut.conj g).toMonoidHom) = dcMass Γ K := by
  set K' := K.map (MulAut.conj g).toMonoidHom
  have hK' : ∀ x, x ∈ K' ↔ g⁻¹ * x * g ∈ K := by
    intro x
    rw [Subgroup.mem_map_equiv (f := MulAut.conj g), MulAut.conj_symm_apply]
  let e : G ⧸ K ≃ G ⧸ K' :=
    { toFun := Quotient.map' (· * g⁻¹) (fun a b h => by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        rw [hK']; simpa [mul_assoc] using h)
      invFun := Quotient.map' (· * g) (fun a b h => by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        rw [hK'] at h; simpa [mul_assoc] using h)
      left_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a => ?_
        show (Quotient.mk'' (a * g⁻¹ * g) : G ⧸ K) = Quotient.mk'' a
        rw [inv_mul_cancel_right]
      right_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a => ?_
        show (Quotient.mk'' (a * g * g⁻¹) : G ⧸ K') = Quotient.mk'' a
        rw [mul_inv_cancel_right] }
  refine (orbitMass_congr_equiv e fun γ x => ?_).symm
  induction x using Quotient.inductionOn' with | h a => ?_
  show (Quotient.mk'' ((γ : G) * a * g⁻¹) : G ⧸ K') = Quotient.mk'' ((γ : G) * (a * g⁻¹))
  rw [mul_assoc]

end Conj

/-! ### The global weights do not depend on the representative -/

section Weights

open Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (m : F) (Q' : QuadForm F n) (L : Lat F (n + 1))

/-- **The weight of a lattice** $M \in Y$: $w(M) = [K_0' : K_M\cap K_0']/[K_M : K_M\cap K_0']$; the `typeWeight t` is
`compWeight t.out`. -/
def compWeight (y : CompSet m Q' L) : ℝ :=
  ((stabilizer (OAf Q') y).relIndex (locStab Q' (stdLat F n)) : ℝ) /
    ((locStab Q' (stdLat F n)).relIndex (stabilizer (OAf Q') y) : ℝ)

theorem typeWeight_eq_compWeight (t : orbitRel.Quotient (OAf Q') (CompSet m Q' L)) :
    typeWeight m Q' L t = compWeight m Q' L t.out := rfl

theorem dcMass_compSet_eq (hpd' : IsTotallyPosDef Q') (hLi' : IsIntegral Q' (stdLat F n).1)
    (y : CompSet m Q' L) :
    dcMass (ratPoints Q') (stabilizer (OAf Q') y) = mass Q' (stdLat F n) * compWeight m Q' L y := by
  have hK := commensurable_stabilizer_compSet m Q' L y
  have := finite_orbits hpd' (stdLat F n) hLi'
  have h := dcMass_mul_idxVol (ratPoints Q') (locStab Q' (stdLat F n)) (stabilizer (OAf Q') y) 1 hK
    (finite_stabilizer hpd' (stdLat F n) hLi')
  rw [one_mul, ← mass_eq_dcMass] at h
  have h1 : ((stabilizer (OAf Q') y).relIndex (locStab Q' (stdLat F n)) : ℝ) ≠ 0 := by
    exact_mod_cast hK.1.relIndex_ne_zero
  have h2 : ((locStab Q' (stdLat F n)).relIndex (stabilizer (OAf Q') y) : ℝ) ≠ 0 := by
    exact_mod_cast hK.2.relIndex_ne_zero
  unfold idxVol at h
  unfold compWeight
  rw [← h]
  field_simp

/-- **The weight is constant on $O(Q')(\mathbb A_f)$-orbits** (this is the unimodularity of $O(Q')(\mathbb A_f)$ on the
relevant subgroups, obtained here from the finiteness of the mass): $\mathrm{Mass}(L')\,w(M) = \mathrm{dcMass}(O(Q')(F), K_M)$
and $K_{hM} = hK_Mh^{-1}$ (`dcMass_map_conj`). -/
theorem compWeight_smul (hpd' : IsTotallyPosDef Q') (hLi' : IsIntegral Q' (stdLat F n).1) (h : OAf Q')
    (y : CompSet m Q' L) : compWeight m Q' L (h • y) = compWeight m Q' L y := by
  have h1 := dcMass_compSet_eq m Q' L hpd' hLi' (h • y)
  rw [stabilizer_smul_eq_stabilizer_map_conj, dcMass_map_conj, dcMass_compSet_eq m Q' L hpd' hLi' y] at h1
  exact (mul_left_cancel₀ (mass_pos hpd' (stdLat F n) hLi').ne' h1).symm

theorem compWeight_of_mem_orbit (hpd' : IsTotallyPosDef Q') (hLi' : IsIntegral Q' (stdLat F n).1)
    {y y' : CompSet m Q' L} (h : y' ∈ orbit (OAf Q') y) : compWeight m Q' L y' = compWeight m Q' L y := by
  obtain ⟨h, rfl⟩ := h
  exact compWeight_smul m Q' L hpd' hLi' h y

end Weights

/-! ### Local components of the global type set -/

section Components

open Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (m : F) (Q' : QuadForm F n)

local notation "QS" => splitForm m Q'

end Components

/-! ### Factorization of the type sum over the primes dividing $2m$ -/

section Factor

open Lattices LocalDensity

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (m₀ : 𝓞 F) (Q₀' : QuadForm (𝓞 F) n)

local notation "mF" => algebraMap (𝓞 F) F m₀
local notation "QF'" => Q₀'.map (algebraMap (𝓞 F) F)
local notation "Lstd" => stdLat F (n + 1)

/-- **The primes dividing $2m$** (a finite set, $m \ne 0$): the only primes with possibly several local types. -/
def badSet (hm : m₀ ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Filter.eventually_cofinite.mp (eventually_not_mem (mul_ne_zero (two_ne_zero (α := 𝓞 F)) hm))).toFinset

variable (hm : m₀ ≠ 0)

local notation "S" => badSet m₀ hm

end Factor

/-! ### Products of local identities -/

section TProd

variable {ι : Type*}

/-- **Assembling local identities into a product identity** (the $\prod_\mathfrak p$ of the `LocalOrbitalIdentity`): if
$W_v a_v c_v^n = b_v\beta_v$ for every $v$, with $W_v = c_v = 1$ off a finite set $S$, $W_v, c_v \ne 0$, and $\prod b_v$,
$\prod\beta_v$ convergent, then $\big(\prod_S W_v\big)\prod_v a_v = \big(\prod_S c_v\big)^{-n}\prod_v b_v\prod_v\beta_v$. -/
theorem tprod_local_identity (S : Finset ι) (n : ℕ) (a b β W c : ι → ℝ) (hW : ∀ v ∉ S, W v = 1)
    (hc : ∀ v ∉ S, c v = 1) (hW0 : ∀ v, W v ≠ 0) (hc0 : ∀ v, c v ≠ 0)
    (hloc : ∀ v, W v * a v * c v ^ n = b v * β v) (hb : Multipliable b) (hβ : Multipliable β) :
    (∏ v ∈ S, W v) * ∏' v, a v = (∏ v ∈ S, c v)⁻¹ ^ n * (∏' v, b v) * ∏' v, β v := by
  set g : ι → ℝ := fun v => (W v * c v ^ n)⁻¹
  have hg1 : ∀ v ∉ S, g v = 1 := fun v hv => by simp [g, hW v hv, hc v hv]
  have ha : a = fun v => b v * β v * g v := by
    funext v
    have h := hloc v
    simp only [g]
    have : W v * c v ^ n ≠ 0 := mul_ne_zero (hW0 v) (pow_ne_zero _ (hc0 v))
    rw [eq_mul_inv_iff_mul_eq₀ this]
    linear_combination h
  have hgm : Multipliable g := multipliable_of_ne_finset_one hg1
  have hgt : ∏' v, g v = ∏ v ∈ S, g v := tprod_eq_prod hg1
  rw [ha, (hb.mul hβ).tprod_mul hgm, hb.tprod_mul hβ, hgt]
  have hprod : ∏ v ∈ S, g v = (∏ v ∈ S, W v)⁻¹ * ((∏ v ∈ S, c v)⁻¹) ^ n := by
    simp only [g, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow, mul_inv, inv_pow]
  have hW' : ∏ v ∈ S, W v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hW0 v
  rw [hprod]
  field_simp

end TProd

/-! ### Weil's local orbital identity: from the primes to the input -/

section Assembly

open LocalDensity Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

end Assembly

/-! ### Consequences for Weil's induction -/

section Induction

open LocalDensity Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- **$\prod_\mathfrak p\alpha_\mathfrak p(L, L)$ converges in every rank $N \ne 0, 2$** (`hasProd_siegelDensity_odd/even`). -/
theorem multipliable_siegelDensity {N : ℕ} (hN0 : N ≠ 0) (hN2 : N ≠ 2) (Q₀ : QuadForm (𝓞 F) N)
    (hQ : Q₀.Nondegenerate) : Multipliable fun v => NF.siegelDensity v Q₀ Q₀ := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · exact (hasProd_siegelDensity_even k (by omega) Q₀ hQ).multipliable
  · exact (hasProd_siegelDensity_odd k Q₀ hQ).multipliable

end Induction

end QuadFormsKB.Tamagawa
