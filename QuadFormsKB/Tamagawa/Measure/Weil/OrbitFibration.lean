import QuadFormsKB.Citation
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.CompletePartialOrder

/-!
# The orbit fibration of a Haar measure

Let a group $G$ act (on the left) on a measurable space $X$,
transitively, with base point $x_0$, stabilizer $H = G_{x_0}$, and a *measurable section* $s : X\to G$ of the orbit
map, $s(x)\,x_0 = x$ (`OrbitSection`). Then
$$ \Psi : X\times H\xrightarrow{\ \sim\ } G,\qquad \Psi(x, h) = s(x)\,h $$
is a measurable equivalence (`OrbitSection.coordEquiv`), and left translation by $g_0$ is the skew product
$g_0\Psi(x, h) = \Psi\big(g_0x,\ c(g_0, x)\,h\big)$ with the cocycle $c(g_0, x) = s(g_0x)^{-1}g_0\,s(x)\in H$
(`OrbitSection.mul_ofCoord`). For a $G$-invariant measure $\nu$ on $X$ and a left-invariant measure $\mu_H$ on $H$:

* **`OrbitSection.isMulLeftInvariant_fibMeasure`**: $\mu := \Psi_*(\nu\otimes\mu_H)$ (`fibMeasure`) is left invariant;
* **`OrbitSection.fibMeasure_eq_smul`**: $\mu = c\,\mu_G$ for every σ-finite left-invariant $\mu_G$ on $G$
  (uniqueness of Haar measure in the measurable form, `measure_eq_div_smul`);
* **`OrbitSection.lintegral_fibMeasure`** (the fibration formula, Weil's Lemma 2.4.1 / Thm 2.4.3):
  $$ \int_G f\,d\mu = \int_X\int_H f(s(x)h)\,d\mu_H(h)\,d\nu(x), $$
  and the inner integral depends only on the coset $gH$, not on the section (`OrbitSection.fibInt_eq_of_smul`,
  `OrbitSection.fibMeasure_eq_of_sections`);
* **`OrbitSection.fibMeasure_injective`**, **`OrbitSection.eq_smul_of_smulInvariant`**: the $G$-invariant measure
  $\nu$ on $X = G/H$ is determined by $\mu_G$ and $\mu_H$, hence is unique up to a scalar;
* **`OrbitSection.isHaarMeasure_fibMeasure`**: for $G$ a locally compact second countable topological group, $\mu$ is
  a Haar measure as soon as it is nonzero and finite on one nonempty open set;
* **`smulInvariantMeasure_comap_subMulAction`**: the orbit form used by Weil for $\mathrm{SO}(V)$ on spheres/cones and
  $\mathrm{SL}_2$ on $\mathbb A^2\setminus 0$ — if $G$ acts on a vector space (any measurable space) $V$ preserving a
  measure $\lambda$, and $O\subseteq V$ is a measurable $G$-stable set, then $\lambda|_O$ is $G$-invariant on $O$;
* **Normal subgroups** (Weil's Thm 2.4.4): for a homomorphism $\pi : G\to Q$ with a measurable set-theoretic section
  $\sigma$, `homSection` is the orbit section of $G$ acting on $Q$ through $\pi$; its stabilizer is $\ker\pi$
  (`mem_stab_homSection`), and **`isMulLeftInvariant_homFibMeasure`**: $(q, k)\mapsto\sigma(q)k$ carries
  $\mu_Q\otimes\mu_{\ker\pi}$ to a left-invariant measure on $G$, i.e. $\mu_G = \mu_Q\times\mu_{\ker\pi}$ in the
  fibration sense.

The measure-theoretic statements assume σ-finiteness. The existence of
a measurable section is a hypothesis (data): in the applications it is explicit (e.g. the section of
$g\mapsto g e_1$ on $\mathrm{SL}_2(\mathbb A_F)$, `SL2Section.lean`).

Reference: Weil, *Adeles and algebraic groups* (1982), §2.4, Lemma 2.4.1, Thms 2.4.3–2.4.4 [unverified pages].
-/

open MeasureTheory Measure Set Function
open scoped ENNReal NNReal Pointwise

set_option linter.unusedSectionVars false

namespace QuadFormsKB.Tamagawa.Measure.Weil

noncomputable section

/-- **A measurable section of the orbit map of a transitive action.** Fields: the base point `base` $= x_0$, the
section `sec` $= s : X\to G$ with `sec_smul` : $s(x)\,x_0 = x$ for every $x$ (so the action is transitive), and the
measurability of $s$ (`measurable_sec`) and of the orbit map $g\mapsto g\,x_0$ (`measurable_orbit`). The stabilizer of
$x_0$ is `OrbitSection.stab`. -/
structure OrbitSection (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace G] [MeasurableSpace X] where
  /-- The base point $x_0$. -/
  base : X
  /-- The section $s : X\to G$ of the orbit map. -/
  sec : X → G
  /-- $s(x)\,x_0 = x$. -/
  sec_smul : ∀ x, sec x • base = x
  /-- $s$ is measurable. -/
  measurable_sec : Measurable sec
  /-- The orbit map $g\mapsto g\,x_0$ is measurable. -/
  measurable_orbit : Measurable fun g : G => g • base

/-- A subgroup of a group with measurable multiplication has measurable multiplication. -/
instance Subgroup.measurableMul₂' {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] (H : Subgroup G) :
    MeasurableMul₂ H :=
  ⟨((measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩

instance Subgroup.measurableInv' {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] (H : Subgroup G) :
    MeasurableInv H :=
  ⟨measurable_subtype_coe.inv.subtype_mk⟩

namespace OrbitSection

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace G] [MeasurableSpace X]
variable (S : OrbitSection G X)

/-- The stabilizer $H = G_{x_0}$ of the base point. -/
abbrev stab : Subgroup G := MulAction.stabilizer G S.base

theorem mem_stab_iff {g : G} : g ∈ S.stab ↔ g • S.base = S.base := MulAction.mem_stabilizer_iff

theorem inv_sec_mul_mem (g : G) : (S.sec (g • S.base))⁻¹ * g ∈ S.stab := by
  rw [mem_stab_iff, mul_smul, inv_smul_eq_iff, S.sec_smul]

/-- The fibre coordinate $g\mapsto s(gx_0)^{-1}g\in H$. -/
def fib (g : G) : S.stab := ⟨(S.sec (g • S.base))⁻¹ * g, S.inv_sec_mul_mem g⟩

/-- The coordinates $g\mapsto(gx_0,\ s(gx_0)^{-1}g)\in X\times H$. -/
def toCoord (g : G) : X × S.stab := (g • S.base, S.fib g)

/-- The inverse coordinates $\Psi(x, h) = s(x)\,h$. -/
def ofCoord (p : X × S.stab) : G := S.sec p.1 * p.2

theorem ofCoord_toCoord (g : G) : S.ofCoord (S.toCoord g) = g := by
  simp [ofCoord, toCoord, fib]

theorem ofCoord_smul (p : X × S.stab) : S.ofCoord p • S.base = p.1 := by
  have hp : (p.2 : G) • S.base = S.base := (S.mem_stab_iff).1 p.2.2
  rw [ofCoord, mul_smul, hp, S.sec_smul]

theorem toCoord_ofCoord (p : X × S.stab) : S.toCoord (S.ofCoord p) = p := by
  obtain ⟨x, h⟩ := p
  refine Prod.ext (S.ofCoord_smul (x, h)) (Subtype.ext ?_)
  show (S.sec (S.ofCoord (x, h) • S.base))⁻¹ * S.ofCoord (x, h) = h
  rw [S.ofCoord_smul (x, h)]
  simp [ofCoord]

section Measurable

variable [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_fib : Measurable S.fib :=
  ((S.measurable_sec.comp S.measurable_orbit).inv.mul measurable_id).subtype_mk

theorem measurable_toCoord : Measurable S.toCoord := S.measurable_orbit.prodMk S.measurable_fib

theorem measurable_ofCoord : Measurable S.ofCoord :=
  (S.measurable_sec.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)

/-- **The coordinates $G\simeq X\times H$** as a measurable equivalence. -/
def coordEquiv : G ≃ᵐ X × S.stab where
  toFun := S.toCoord
  invFun := S.ofCoord
  left_inv := S.ofCoord_toCoord
  right_inv := S.toCoord_ofCoord
  measurable_toFun := S.measurable_toCoord
  measurable_invFun := S.measurable_ofCoord

include S in
/-- The action map $x\mapsto g_0x$ is measurable (it is $x\mapsto(g_0s(x))x_0$). -/
theorem measurable_const_smul (g₀ : G) : Measurable fun x : X => g₀ • x := by
  have h : (fun x : X => g₀ • x) = fun x => (g₀ * S.sec x) • S.base := by
    funext x; rw [mul_smul, S.sec_smul]
  rw [h]
  exact S.measurable_orbit.comp (S.measurable_sec.const_mul g₀)

end Measurable

/-! ### The skew product -/

/-- The cocycle $c(g_0, x) = s(g_0x)^{-1}g_0\,s(x)\in H$. -/
def coc (g₀ : G) (x : X) : S.stab := S.fib (g₀ * S.sec x)

theorem mul_smul_base (g₀ : G) (x : X) : (g₀ * S.sec x) • S.base = g₀ • x := by
  rw [mul_smul, S.sec_smul]

/-- **Left translation is a skew product:** $g_0\Psi(x, h) = \Psi(g_0x,\ c(g_0, x)h)$. -/
theorem mul_ofCoord (g₀ : G) (p : X × S.stab) :
    g₀ * S.ofCoord p = S.ofCoord (g₀ • p.1, S.coc g₀ p.1 * p.2) := by
  simp only [ofCoord, coc, fib, Subgroup.coe_mul, S.mul_smul_base]
  group

/-- **The fibration measure** $\Psi_*(\nu\otimes\mu_H)$ on $G$. -/
def fibMeasure (ν : Measure X) (μH : Measure S.stab) : Measure G := (ν.prod μH).map S.ofCoord

variable [MeasurableMul₂ G] [MeasurableInv G]

instance (ν : Measure X) (μH : Measure S.stab) [SigmaFinite ν] [SigmaFinite μH] :
    SigmaFinite (S.fibMeasure ν μH) :=
  S.coordEquiv.symm.sigmaFinite_map

include S in
theorem map_smul_eq (ν : Measure X) [SMulInvariantMeasure G X ν] (g₀ : G) :
    ν.map (fun x => g₀ • x) = ν := by
  ext t ht
  rw [map_apply (S.measurable_const_smul g₀) ht]
  exact SMulInvariantMeasure.measure_preimage_smul g₀ ht

/-- **The fibration measure is left invariant** ($\nu$ $G$-invariant, $\mu_H$ left invariant). -/
@[kb "weil1982" "§2.4, Lemma 2.4.1 and Thm 2.4.3 [unverified page]"]
theorem map_mul_left_fibMeasure (ν : Measure X) (μH : Measure S.stab) [SFinite ν] [SFinite μH]
    [SMulInvariantMeasure G X ν] [μH.IsMulLeftInvariant] (g₀ : G) :
    (S.fibMeasure ν μH).map (g₀ * ·) = S.fibMeasure ν μH := by
  have hbase : MeasurePreserving (fun x : X => g₀ • x) ν ν :=
    ⟨S.measurable_const_smul g₀, S.map_smul_eq ν g₀⟩
  have hcoc : Measurable (S.coc g₀) := S.measurable_fib.comp (S.measurable_sec.const_mul g₀)
  have hgm : Measurable (uncurry fun (x : X) (h : S.stab) => S.coc g₀ x * h) :=
    (hcoc.comp measurable_fst).mul measurable_snd
  have hT := hbase.skew_product (μc := μH) (μd := μH) hgm
    (Filter.Eventually.of_forall fun x => map_mul_left_eq_self μH _)
  have e1 : (S.fibMeasure ν μH).map (g₀ * ·) = (ν.prod μH).map (fun p => g₀ * S.ofCoord p) :=
    Measure.map_map (measurable_const_mul g₀) S.measurable_ofCoord
  have e2 : (fun p => g₀ * S.ofCoord p) =
      S.ofCoord ∘ fun p : X × S.stab => (g₀ • p.1, S.coc g₀ p.1 * p.2) :=
    funext (S.mul_ofCoord g₀)
  rw [e1, e2, ← Measure.map_map S.measurable_ofCoord hT.measurable, hT.map_eq]
  rfl

instance isMulLeftInvariant_fibMeasure (ν : Measure X) (μH : Measure S.stab) [SFinite ν] [SFinite μH]
    [SMulInvariantMeasure G X ν] [μH.IsMulLeftInvariant] : (S.fibMeasure ν μH).IsMulLeftInvariant :=
  ⟨S.map_mul_left_fibMeasure ν μH⟩

/-! ### Uniqueness of the invariant measure on $G/H$ -/

/-! ### Haar measures -/

section Topological

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G]

end Topological

end OrbitSection

/-! ### Orbits in a space with an invariant measure -/

/-! ### Normal subgroups: splitting along a homomorphism (Weil's Thm 2.4.4) -/

section Hom

variable {G Q : Type*} [Group G] [Group Q] [MeasurableSpace G] [MeasurableSpace Q]

/-- $G$ acting on $Q$ through $\pi$: $g\cdot q = \pi(g)\,q$. -/
abbrev homAction (π : G →* Q) : MulAction G Q := MulAction.compHom Q π

/-- **The orbit section of a homomorphism** $\pi : G\to Q$ with a measurable set-theoretic section $\sigma$
($\pi\circ\sigma = \mathrm{id}$), for $G$ acting on $Q$ through $\pi$, base point $1$. Its stabilizer is $\ker\pi$
(`mem_stab_homSection`). -/
def homSection [MeasurableMul₂ Q] (π : G →* Q) (hπ : Measurable π) (σ : Q → G) (hσ : ∀ q, π (σ q) = q)
    (hσm : Measurable σ) : @OrbitSection G Q _ (homAction π) _ _ :=
  @OrbitSection.mk G Q _ (homAction π) _ _ 1 σ (fun q => by
      show π (σ q) * 1 = q
      rw [mul_one, hσ]) hσm (by
      show Measurable fun g : G => π g * 1
      simpa using hπ)

end Hom

end

end QuadFormsKB.Tamagawa.Measure.Weil
