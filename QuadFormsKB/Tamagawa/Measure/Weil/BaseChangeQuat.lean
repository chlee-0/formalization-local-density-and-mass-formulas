import QuadFormsKB.Tamagawa.Measure.Weil.QuatUnits
import Mathlib.Algebra.QuadraticAlgebra.Defs
import QuadFormsKB.Tamagawa.Measure.Weil.BaseChange

/-!
# Base change for a quadratic extension: rings, quaternion units, transport of covolumes

$k' = K$ is a quadratic extension of $k$ given by a $k$-basis $b = (1,\delta)$ with $\delta^2 = d\in k$
(`hb0 : b 0 = 1`, `hb1 : b 1 * b 1 = algebraMap k K d`). Then $E = k[\delta] = $ `QuadraticAlgebra k d 0`
and $E\otimes_k\mathbb A_k = $ `QuadAdele d` $=$ `QuadraticAlgebra (Adeles k) d 0` (topology from the coordinates
$(\mathrm{re},\mathrm{im})\in\mathbb A_k^2$, i.e. from the $k$-structure only).

* **`quadBaseChange`** : `QuadAdele d ≃+* Adeles K`, $x + y\omega\mapsto\iota(x) + \delta\,\iota(y)$, a ring isomorphism
  and a homeomorphism (`continuous_quadBaseChange`, `continuous_quadBaseChange_symm`); it is `adeleBaseChange b` in
  coordinates (`quadBaseChange_eq`), and maps $E$ onto $K$ (`quadBaseChange_quadDiag`).
* **`quatBaseChange`** : for $\alpha,\beta\in k$, $\mathbb H[E\otimes\mathbb A_k,\alpha,\beta] = D_E\otimes_k\mathbb A_k$
  (`QuatQuadAdele d α β`) $\cong\mathbb H[\mathbb A_K,\alpha,\beta] = D'\otimes_K\mathbb A_K$ (`QuatAdele`), a ring isomorphism
  and homeomorphism, hence **`quatUnitsBaseChange`** : $(D_E\otimes_k\mathbb A_k)^\times\cong(D'\otimes_K\mathbb A_K)^\times$
  as topological groups, mapping $D_E^\times$ onto $D'^\times$ (`map_quatUnitsSub_quatUnitsBaseChange_symm`) and
  commuting with the reduced norm (`normSq_quatBaseChange`), so also $\mathrm{SL}_1$ onto $\mathrm{SL}_1$.
* **`covolume_map_continuousMulEquiv`** (generic) and **`covolume_quatUnitsBaseChange`**: for any left-invariant
  measure $\mu$ on $(D'\otimes\mathbb A_K)^\times$ for which $D'^\times$ has a fundamental domain, the covolume of
  $(R_{K/k}D'^\times)(k) = D_E^\times$ in $(R_{K/k}D'^\times)(\mathbb A_k)$ for the transported measure equals the covolume
  of $D'^\times$ in $(D'\otimes\mathbb A_K)^\times$ for $\mu$ (the Weil-restriction viewpoint).
* `basisOneDelta`: the basis $(1,\delta)$ of $K = k(\delta)$; **`quadSplit`**: the split case $d = c^2$,
  $E\otimes_k\mathbb A_k\cong\mathbb A_k\times\mathbb A_k$ (ring isomorphism and homeomorphism).
-/

open IsDedekindDomain NumberField Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped ENNReal Quaternion

namespace QuadFormsKB.Tamagawa.Measure.Weil

noncomputable section

section CovolumeTransport

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

end CovolumeTransport

section Quadratic

set_option synthInstance.maxHeartbeats 400000

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

variable (k) in
/-- $E\otimes_k\mathbb A_k$ for $E = k[\omega]/(\omega^2 - d)$: `QuadraticAlgebra (Adeles k) d 0`. -/
abbrev QuadAdele (d : k) : Type := QuadraticAlgebra (Adeles k) (diagRing k d) 0

/-- The topology of $E\otimes_k\mathbb A_k$: induced by the coordinates $(\mathrm{re},\mathrm{im})\in\mathbb A_k^2$. -/
instance (d : k) : TopologicalSpace (QuadAdele k d) :=
  TopologicalSpace.induced (fun z => (z.re, z.im)) inferInstance

theorem continuous_quadCoord (d : k) : Continuous fun z : QuadAdele k d => (z.re, z.im) :=
  continuous_induced_dom

theorem continuous_quad_re (d : k) : Continuous fun z : QuadAdele k d => z.re := (continuous_quadCoord d).fst

theorem continuous_quad_im (d : k) : Continuous fun z : QuadAdele k d => z.im := (continuous_quadCoord d).snd

theorem continuous_quad_iff {X : Type*} [TopologicalSpace X] (d : k) {f : X → QuadAdele k d} :
    Continuous f ↔ Continuous (fun x => (f x).re) ∧ Continuous (fun x => (f x).im) :=
  ⟨fun h => ⟨(continuous_quad_re d).comp h, (continuous_quad_im d).comp h⟩,
    fun ⟨h0, h1⟩ => continuous_induced_rng.mpr (h0.prodMk h1)⟩

local instance (d : k) : ContinuousAdd (QuadAdele k d) := ⟨by
  have h0 := continuous_quad_re d; have h1 := continuous_quad_im d
  refine (continuous_quad_iff d).mpr ⟨?_, ?_⟩ <;>
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;> fun_prop⟩

local instance (d : k) : ContinuousNeg (QuadAdele k d) := ⟨by
  have h0 := continuous_quad_re d; have h1 := continuous_quad_im d
  refine (continuous_quad_iff d).mpr ⟨?_, ?_⟩ <;>
    simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg] <;> fun_prop⟩

local instance (d : k) : ContinuousMul (QuadAdele k d) := ⟨by
  have h0 := continuous_quad_re d; have h1 := continuous_quad_im d
  refine (continuous_quad_iff d).mpr ⟨?_, ?_⟩ <;>
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> fun_prop⟩

instance (d : k) : IsTopologicalRing (QuadAdele k d) := {}

variable {d : k} {b : Module.Basis (Fin 2) k K}

/-- $x + y\omega\mapsto\iota(x) + \delta\,\iota(y)$, $\delta = b_1$. -/
def quadBaseChangeHom (hb1 : b 1 * b 1 = algebraMap k K d) : QuadAdele k d →+* Adeles K where
  toFun z := adeleMap k K z.re + diagRing K (b 1) * adeleMap k K z.im
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    have hδ : diagRing K (b 1) * diagRing K (b 1) = adeleMap k K (diagRing k d) := by
      rw [← map_mul, hb1, diagRing_apply, diagRing_apply, adeleMap_diag]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero,
      map_zero]
    linear_combination (adeleMap k K z.im * adeleMap k K w.im) * hδ.symm
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring

theorem quadBaseChangeHom_eq (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = algebraMap k K d) (z : QuadAdele k d) :
    quadBaseChangeHom hb1 z = adeleBaseChange b ![z.re, z.im] := by
  rw [adeleBaseChange_apply, Fin.sum_univ_two, hb0, map_one, one_mul]
  rfl

theorem quadBaseChangeHom_bijective (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = algebraMap k K d) :
    Function.Bijective (quadBaseChangeHom hb1) := by
  refine ⟨fun z w h => ?_, fun y => ?_⟩
  · rw [quadBaseChangeHom_eq hb0, quadBaseChangeHom_eq hb0] at h
    have h' := (adeleBaseChange b).injective h
    exact QuadraticAlgebra.ext (congrFun h' 0) (congrFun h' 1)
  · refine ⟨⟨(adeleBaseChange b).symm y 0, (adeleBaseChange b).symm y 1⟩, ?_⟩
    rw [quadBaseChangeHom_eq hb0]
    have : (![(adeleBaseChange b).symm y 0, (adeleBaseChange b).symm y 1] : Fin 2 → Adeles k) =
        (adeleBaseChange b).symm y := by
      funext i; fin_cases i <;> rfl
    simp only [this, ContinuousAddEquiv.apply_symm_apply]

/-- **$E\otimes_k\mathbb A_k\cong\mathbb A_K$ as rings** for a quadratic extension $K = k(\delta)$, $\delta^2 = d$. -/
def quadBaseChange (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = algebraMap k K d) : QuadAdele k d ≃+* Adeles K :=
  RingEquiv.ofBijective _ (quadBaseChangeHom_bijective hb0 hb1)

variable (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = algebraMap k K d)

theorem quadBaseChange_apply (z : QuadAdele k d) :
    quadBaseChange hb0 hb1 z = adeleMap k K z.re + diagRing K (b 1) * adeleMap k K z.im := rfl

theorem quadBaseChange_eq (z : QuadAdele k d) :
    quadBaseChange hb0 hb1 z = adeleBaseChange b ![z.re, z.im] := quadBaseChangeHom_eq hb0 hb1 z

theorem quadBaseChange_symm_apply (y : Adeles K) :
    (quadBaseChange hb0 hb1).symm y = ⟨(adeleBaseChange b).symm y 0, (adeleBaseChange b).symm y 1⟩ := by
  apply (quadBaseChange hb0 hb1).injective
  rw [RingEquiv.apply_symm_apply, quadBaseChange_eq]
  have : (![(adeleBaseChange b).symm y 0, (adeleBaseChange b).symm y 1] : Fin 2 → Adeles k) =
      (adeleBaseChange b).symm y := by
    funext i; fin_cases i <;> rfl
  simp only [this, ContinuousAddEquiv.apply_symm_apply]

theorem continuous_quadBaseChange_symm : Continuous (quadBaseChange hb0 hb1).symm := by
  have : ((quadBaseChange hb0 hb1).symm : Adeles K → QuadAdele k d) =
      fun y => ⟨(adeleBaseChange b).symm y 0, (adeleBaseChange b).symm y 1⟩ :=
    funext (quadBaseChange_symm_apply hb0 hb1)
  rw [this]
  refine continuous_induced_rng.mpr ?_
  exact ((continuous_apply 0).comp (adeleBaseChange b).symm.continuous).prodMk
    ((continuous_apply 1).comp (adeleBaseChange b).symm.continuous)

variable (d) in
/-- The $k$-points: $E = $ `QuadraticAlgebra k d 0` $\to E\otimes_k\mathbb A_k$, coordinatewise diagonal. -/
def quadDiag : QuadraticAlgebra k d 0 →+* QuadAdele k d where
  toFun z := ⟨diagRing k z.re, diagRing k z.im⟩
  map_one' := QuadraticAlgebra.ext (by simp [QuadraticAlgebra.re_one]) (by simp [QuadraticAlgebra.im_one])
  map_mul' z w := QuadraticAlgebra.ext (by simp) (by simp)
  map_zero' := QuadraticAlgebra.ext (by simp) (by simp)
  map_add' z w := QuadraticAlgebra.ext (by simp) (by simp)

/-- $E\to K$, $x + y\omega\mapsto x + y\delta$ (an isomorphism, `quadField_bijective`). -/
def quadField : QuadraticAlgebra k d 0 →+* K where
  toFun z := algebraMap k K z.re + b 1 * algebraMap k K z.im
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero]
    linear_combination (algebraMap k K z.im * algebraMap k K w.im) * hb1.symm
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring

include hb0 in
theorem quadField_eq (z : QuadraticAlgebra k d 0) :
    quadField hb1 z = b.equivFun.symm ![z.re, z.im] := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hb0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one]
  rw [mul_comm]; rfl

include hb0 in
theorem quadField_bijective : Function.Bijective (quadField (d := d) hb1) := by
  refine ⟨fun z w h => ?_, fun y => ⟨⟨b.equivFun y 0, b.equivFun y 1⟩, ?_⟩⟩
  · rw [quadField_eq hb0, quadField_eq hb0] at h
    have h' := b.equivFun.symm.injective h
    exact QuadraticAlgebra.ext (congrFun h' 0) (congrFun h' 1)
  · rw [quadField_eq hb0]
    have : (![b.equivFun y 0, b.equivFun y 1] : Fin 2 → k) = b.equivFun y := by
      funext i; fin_cases i <;> rfl
    rw [this, LinearEquiv.symm_apply_apply]

/-- $\Theta$ maps $E$ onto $K$: $\Theta(\mathrm{diag}\,z) = \mathrm{diag}(x + y\delta)$. -/
theorem quadBaseChange_quadDiag (z : QuadraticAlgebra k d 0) :
    quadBaseChange hb0 hb1 (quadDiag d z) = diagRing K (quadField hb1 z) := by
  rw [quadBaseChange_apply]
  change adeleMap k K (diag k z.re) + diagRing K (b 1) * adeleMap k K (diag k z.im) = _
  rw [adeleMap_diag, adeleMap_diag, ← diagRing_apply, ← diagRing_apply, ← map_mul, ← map_add]
  rfl

end Quadratic

section Quaternion

set_option synthInstance.maxHeartbeats 400000

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

variable (k) in
/-- $D_E\otimes_k\mathbb A_k = \mathbb H[E\otimes_k\mathbb A_k,\alpha,\beta]$ for $\alpha,\beta\in k$. -/
abbrev QuatQuadAdele (d α β : k) : Type :=
  ℍ[QuadAdele k d, (⟨diagRing k α, 0⟩ : QuadAdele k d), 0, (⟨diagRing k β, 0⟩ : QuadAdele k d)]

/-- Coordinates $1,i,j,k$ of $D_E\otimes_k\mathbb A_k$. -/
abbrev quatQuadCoord (d α β : k) : QuatQuadAdele k d α β ≃ₗ[QuadAdele k d] (Fin 4 → QuadAdele k d) :=
  QuaternionAlgebra.linearEquivTuple _ _ _

/-- The topology of $D_E\otimes_k\mathbb A_k$: from the coordinates in $(E\otimes\mathbb A_k)^4 = \mathbb A_k^8$. -/
instance (d α β : k) : TopologicalSpace (QuatQuadAdele k d α β) :=
  TopologicalSpace.induced (quatQuadCoord d α β) inferInstance

theorem continuous_quatQuadCoord (d α β : k) (i : Fin 4) :
    Continuous fun x : QuatQuadAdele k d α β => quatQuadCoord d α β x i :=
  (continuous_apply i).comp continuous_induced_dom

variable {d : k} {b : Module.Basis (Fin 2) k K} (hb0 : b 0 = 1) (hb1 : b 1 * b 1 = algebraMap k K d)
  (α β : k)

theorem quadBaseChange_const (t : k) :
    quadBaseChange hb0 hb1 ⟨diagRing k t, 0⟩ = diag K (algebraMap k K t) := by
  rw [quadBaseChange_apply]
  change adeleMap k K (diag k t) + diagRing K (b 1) * adeleMap k K 0 = _
  rw [adeleMap_diag, map_zero, mul_zero, add_zero]

theorem quadBaseChange_symm_const (t : k) :
    (quadBaseChange hb0 hb1).symm (diag K (algebraMap k K t)) = ⟨diagRing k t, 0⟩ := by
  rw [RingEquiv.symm_apply_eq, quadBaseChange_const]

/-- **$D_E\otimes_k\mathbb A_k\cong D'\otimes_K\mathbb A_K$** ($D' = \mathbb H[K,\alpha,\beta]$), coordinatewise
`quadBaseChange`. -/
def quatBaseChange :
    QuatQuadAdele k d α β ≃+* QuatAdele (F := K) (algebraMap k K α) (algebraMap k K β) :=
  RingEquiv.ofRingHom
    (QuaternionAlgebra.mapRingHom (quadBaseChange hb0 hb1).toRingHom (quadBaseChange_const hb0 hb1 α)
      (map_zero _) (quadBaseChange_const hb0 hb1 β))
    (QuaternionAlgebra.mapRingHom (quadBaseChange hb0 hb1).symm.toRingHom
      (quadBaseChange_symm_const hb0 hb1 α) (map_zero _) (quadBaseChange_symm_const hb0 hb1 β))
    (RingHom.ext fun x => QuaternionAlgebra.ext ((quadBaseChange hb0 hb1).apply_symm_apply x.re)
      ((quadBaseChange hb0 hb1).apply_symm_apply x.imI) ((quadBaseChange hb0 hb1).apply_symm_apply x.imJ)
      ((quadBaseChange hb0 hb1).apply_symm_apply x.imK))
    (RingHom.ext fun x => QuaternionAlgebra.ext ((quadBaseChange hb0 hb1).symm_apply_apply x.re)
      ((quadBaseChange hb0 hb1).symm_apply_apply x.imI) ((quadBaseChange hb0 hb1).symm_apply_apply x.imJ)
      ((quadBaseChange hb0 hb1).symm_apply_apply x.imK))

@[simp] theorem quatBaseChange_re (x : QuatQuadAdele k d α β) :
    (quatBaseChange hb0 hb1 α β x).re = quadBaseChange hb0 hb1 x.re := rfl
@[simp] theorem quatBaseChange_imI (x : QuatQuadAdele k d α β) :
    (quatBaseChange hb0 hb1 α β x).imI = quadBaseChange hb0 hb1 x.imI := rfl
@[simp] theorem quatBaseChange_imJ (x : QuatQuadAdele k d α β) :
    (quatBaseChange hb0 hb1 α β x).imJ = quadBaseChange hb0 hb1 x.imJ := rfl
@[simp] theorem quatBaseChange_imK (x : QuatQuadAdele k d α β) :
    (quatBaseChange hb0 hb1 α β x).imK = quadBaseChange hb0 hb1 x.imK := rfl

theorem continuous_quatBaseChange_symm : Continuous (quatBaseChange hb0 hb1 α β).symm := by
  have hq := continuous_quadBaseChange_symm hb0 hb1
  refine continuous_induced_rng.mpr (continuous_pi fun i => ?_)
  fin_cases i
  · exact hq.comp (continuous_re _ _)
  · exact hq.comp (continuous_imI _ _)
  · exact hq.comp (continuous_imJ _ _)
  · exact hq.comp (continuous_imK _ _)

/-! ### $k$-points and $K$-points; transport of covolumes -/

theorem continuous_quatQuad_iff {X : Type*} [TopologicalSpace X] (d α β : k) {f : X → QuatQuadAdele k d α β} :
    Continuous f ↔ Continuous (fun x => (f x).re) ∧ Continuous (fun x => (f x).imI) ∧
      Continuous (fun x => (f x).imJ) ∧ Continuous (fun x => (f x).imK) := by
  refine ⟨fun h => ⟨(continuous_quatQuadCoord d α β 0).comp h, (continuous_quatQuadCoord d α β 1).comp h,
    (continuous_quatQuadCoord d α β 2).comp h, (continuous_quatQuadCoord d α β 3).comp h⟩,
    fun ⟨h0, h1, h2, h3⟩ => ?_⟩
  refine continuous_induced_rng.mpr (continuous_pi fun i => ?_)
  fin_cases i
  exacts [h0, h1, h2, h3]

instance (d α β : k) : ContinuousMul (QuatQuadAdele k d α β) := ⟨by
  set P := QuatQuadAdele k d α β × QuatQuadAdele k d α β
  have c0 := continuous_quatQuadCoord d α β 0
  have c1 := continuous_quatQuadCoord d α β 1
  have c2 := continuous_quatQuadCoord d α β 2
  have c3 := continuous_quatQuadCoord d α β 3
  have hf : Continuous fun p : P => p.1.re := c0.comp continuous_fst
  have hs : Continuous fun p : P => p.2.re := c0.comp continuous_snd
  have hf1 : Continuous fun p : P => p.1.imI := c1.comp continuous_fst
  have hs1 : Continuous fun p : P => p.2.imI := c1.comp continuous_snd
  have hf2 : Continuous fun p : P => p.1.imJ := c2.comp continuous_fst
  have hs2 : Continuous fun p : P => p.2.imJ := c2.comp continuous_snd
  have hf3 : Continuous fun p : P => p.1.imK := c3.comp continuous_fst
  have hs3 : Continuous fun p : P => p.2.imK := c3.comp continuous_snd
  refine (continuous_quatQuad_iff d α β).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul] <;> fun_prop⟩

instance measurableSpace_quatQuadUnits (d α β : k) : MeasurableSpace (QuatQuadAdele k d α β)ˣ := borel _

instance (d α β : k) : BorelSpace (QuatQuadAdele k d α β)ˣ := ⟨rfl⟩

end Quaternion

/-! ### The basis $(1,\delta)$, and the split case $E = k\times k$ -/

section Basis

variable {k K : Type} [Field k] [Field K] [Algebra k K]

end Basis

section Split

set_option synthInstance.maxHeartbeats 400000

variable {k : Type} [Field k] [NumberField k] {d : k}

end Split

end

end QuadFormsKB.Tamagawa.Measure.Weil
