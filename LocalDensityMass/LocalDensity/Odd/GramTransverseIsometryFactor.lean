import LocalDensityMass.LocalDensity.Odd.GramTransverseFibreInvariance
import LocalDensityMass.LocalDensity.Odd.GramTransverseProduct

/-! The isometry factor of the integral Gram tube.

For the diagonal Gram `G = diag(π^{s t} u_t)` over the valuation ring `A`, every integral
matrix `X` in the Gram tube factors uniquely as `g · T(y)` with `g` an integral isometry
and `T(y)` the checked upper transversal (`gramTubeProductHomeomorph`). The map `Ψ`
sends `X` to `g`, read in `matrixIsometryGroup G`, and sends matrices outside the tube to
`1`. It is measurable, and on the tube it is equivariant for left multiplication by the
isometry group. With the fibre-invariance lemma this gives left invariance and the Haar
form of every fibre measure `map Ψ (ν.restrict S)` for an invariant measurable `S` inside
the tube. -/

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal Classical

namespace LocalDensity.Common

/-- Pushforward of an invariant restricted measure by a map that is equivariant on the
restricting set is left invariant. -/
theorem isMulLeftInvariant_map_restrict_of_equivariantOn {H X : Type*} [Group H]
    [MeasurableSpace H] [MeasurableMul H] [MeasurableSpace X]
    (act : H → X → X) (hact : ∀ h, Measurable (act h)) (ν : Measure X)
    (hν : ∀ h, Measure.map (act h) ν = ν) (Ψ : X → H) (hΨ : Measurable Ψ)
    (S : Set X) (hS : MeasurableSet S) (hequiv : ∀ h, ∀ x ∈ S, Ψ (act h x) = h * Ψ x)
    (hSinv : ∀ h x, act h x ∈ S ↔ x ∈ S) :
    (Measure.map Ψ (ν.restrict S)).IsMulLeftInvariant := by
  refine ⟨fun h => ?_⟩
  rw [Measure.map_map (measurable_const_mul h) hΨ]
  have hcomp : Measure.map ((fun x => h * x) ∘ Ψ) (ν.restrict S) =
      Measure.map (Ψ ∘ act h) (ν.restrict S) := by
    refine Measure.map_congr ((ae_restrict_mem hS).mono fun x hx => ?_)
    change h * Ψ x = Ψ (act h x)
    rw [hequiv h x hx]
  rw [hcomp, ← Measure.map_map hΨ (hact h)]
  congr 1
  have hpre : act h ⁻¹' S = S := by
    ext x
    exact hSinv h x
  conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map (hact h) hS, hν h]

end LocalDensity.Common

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.Common

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

section Integral

variable (A : Subring K)

/-- The integral part of a matrix: entries in `A` are kept, other entries become `0`. -/
def integralPart (X : M) : Matrix (Fin n) (Fin n) A :=
  fun a b => if h : X a b ∈ A then ⟨X a b, h⟩ else 0

theorem mapMatrix_integralPart {X : M} (hX : ∀ a b, X a b ∈ A) :
    A.subtype.mapMatrix (integralPart A X) = X := by
  ext a b
  change ((integralPart A X a b : A) : K) = X a b
  simp only [integralPart, dif_pos (hX a b)]

theorem integralPart_mapMatrix (Y : Matrix (Fin n) (Fin n) A) :
    integralPart A (A.subtype.mapMatrix Y) = Y := by
  refine Matrix.ext fun a b => ?_
  change (if h : ((Y a b : A) : K) ∈ A then (⟨(Y a b : K), h⟩ : A) else 0) = Y a b
  rw [dif_pos (Y a b).property]

/-- The integral Gram tube as a set of `K`-matrices. -/
def integralTubeSet (G : Matrix (Fin n) (Fin n) A) (π : A) (j : ℕ) : Set M :=
  {X | (∀ a b, X a b ∈ A) ∧
    ∀ p : Upper n, π ^ j ∣ ((integralPart A X).transpose * G * integralPart A X - G) p.val.1 p.val.2}

end Integral

section Factor

variable (A : Subring K) [IsDiscreteValuationRing A] [CompactSpace A]

/-- The isometry group and the subtype of unit isometries used by the product. -/
def isometryGroupEquiv (G : Matrix (Fin n) (Fin n) A) :
    matrixIsometryGroup G ≃
      {g : Matrix (Fin n) (Fin n) A // IsUnit g ∧ g.transpose * G * g = G} where
  toFun v := ⟨((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A),
    (v : (Matrix (Fin n) (Fin n) A)ˣ).isUnit, v.property⟩
  invFun g := ⟨g.property.1.unit, by
    rw [mem_matrixIsometryGroup, IsUnit.unit_spec]
    exact g.property.2⟩
  left_inv v := by
    apply Subtype.ext
    apply Units.ext
    exact IsUnit.unit_spec ((v : (Matrix (Fin n) (Fin n) A)ˣ).isUnit)
  right_inv g := by
    apply Subtype.ext
    exact IsUnit.unit_spec g.property.1

theorem continuous_isometryGroupEquiv_symm (G : Matrix (Fin n) (Fin n) A) :
    Continuous (isometryGroupEquiv A G).symm := by
  have hcont : Continuous (isometryGroupEquiv A G) :=
    Continuous.subtype_mk (Units.continuous_val.comp continuous_subtype_val) _
  exact (hcont.homeoOfEquivCompactToT2).symm.continuous

variable (I : Ideal A) [IsAdicComplete I A] (π : A) (hπI : π ∈ I) (hπ : π ≠ 0)
  (hπm : π ∈ IsLocalRing.maximalIdeal A) (s : Fin n → ℕ) (u : Fin n → Aˣ) (j : ℕ)
  (hTwo : IsUnit (2 : A)) (hs : ∀ t, s t < j)

theorem gramTubeProductHomeomorph_apply_val
    (p : {g : Matrix (Fin n) (Fin n) A // IsUnit g ∧ g.transpose *
        Matrix.diagonal (fun t => π ^ s t * (u t : A)) * g =
        Matrix.diagonal (fun t => π ^ s t * (u t : A))} × (Upper n → A)) :
    ((gramTubeProductHomeomorph I π hπI hπ hπm s u j hTwo hs) p).val =
      p.1.val * (gramTubeTransversal I π hπI hπm s u j hTwo hs p.2).val := rfl

/-- The isometry factor: on the integral Gram tube, the isometry part of the checked
product decomposition; outside it, `1`. -/
def isometryFactor (X : M) :
    matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))) :=
  if hX : X ∈ integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j then
    (isometryGroupEquiv A _).symm
      ((gramTubeProductHomeomorph I π hπI hπ hπm s u j hTwo hs).symm
        ⟨integralPart A X, hX.2⟩).1
  else 1

/-- Left multiplication by an isometry preserves the integral Gram tube. -/
theorem mapMatrix_mul_mem_integralTubeSet
    (v : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))
    {X : M} (hX : X ∈ integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j) :
    A.subtype.mapMatrix ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X ∈
        integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j ∧
      integralPart A (A.subtype.mapMatrix
        ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X) =
        ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * integralPart A X := by
  let G := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  let V : Matrix (Fin n) (Fin n) A := ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
  have hV : V.transpose * G * V = G := v.property
  have heq : A.subtype.mapMatrix V * X = A.subtype.mapMatrix (V * integralPart A X) := by
    rw [map_mul, mapMatrix_integralPart A hX.1]
  have hpart : integralPart A (A.subtype.mapMatrix V * X) = V * integralPart A X := by
    rw [heq, integralPart_mapMatrix]
  refine ⟨⟨?_, ?_⟩, hpart⟩
  · intro a b
    rw [heq]
    exact ((V * integralPart A X) a b).property
  · intro p
    rw [hpart]
    have hgram : (V * integralPart A X).transpose * G * (V * integralPart A X) =
        (integralPart A X).transpose * G * integralPart A X := by
      calc (V * integralPart A X).transpose * G * (V * integralPart A X)
          = (integralPart A X).transpose * (V.transpose * G * V) * integralPart A X := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hV]
    rw [hgram]
    exact hX.2 p

/-- **Equivariance on the tube.** -/
theorem isometryFactor_mapMatrix_mul
    (v : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))
    {X : M} (hX : X ∈ integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j) :
    isometryFactor A I π hπI hπ hπm s u j hTwo hs
        (A.subtype.mapMatrix ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X) =
      v * isometryFactor A I π hπI hπ hπm s u j hTwo hs X := by
  obtain ⟨hX', hpart⟩ := mapMatrix_mul_mem_integralTubeSet A π s u j v hX
  let P := gramTubeProductHomeomorph I π hπI hπ hπm s u j hTwo hs
  let V : Matrix (Fin n) (Fin n) A := ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
  have hV : V.transpose * Matrix.diagonal (fun t => π ^ s t * (u t : A)) * V =
      Matrix.diagonal (fun t => π ^ s t * (u t : A)) := v.property
  let q := P.symm ⟨integralPart A X, hX.2⟩
  have hq : q.1.val * (gramTubeTransversal I π hπI hπm s u j hTwo hs q.2).val =
      integralPart A X := by
    rw [← gramTubeProductHomeomorph_apply_val A I π hπI hπ hπm s u j hTwo hs q]
    change (P (P.symm ⟨integralPart A X, hX.2⟩)).val = integralPart A X
    exact congrArg Subtype.val (P.apply_symm_apply _)
  let g' : {g : Matrix (Fin n) (Fin n) A // IsUnit g ∧ g.transpose *
      Matrix.diagonal (fun t => π ^ s t * (u t : A)) * g =
      Matrix.diagonal (fun t => π ^ s t * (u t : A))} :=
    ⟨V * q.1.val, (v : (Matrix (Fin n) (Fin n) A)ˣ).isUnit.mul q.1.property.1, by
      calc (V * q.1.val).transpose * Matrix.diagonal (fun t => π ^ s t * (u t : A)) *
            (V * q.1.val)
          = q.1.val.transpose * (V.transpose * Matrix.diagonal (fun t => π ^ s t * (u t : A)) *
              V) * q.1.val := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hV]; exact q.1.property.2⟩
  have hq' : P.symm ⟨integralPart A (A.subtype.mapMatrix V * X), hX'.2⟩ = (g', q.2) := by
    apply P.injective
    refine (P.apply_symm_apply _).trans ?_
    apply Subtype.ext
    change integralPart A (A.subtype.mapMatrix V * X) =
      V * q.1.val * (gramTubeTransversal I π hπI hπm s u j hTwo hs q.2).val
    rw [hpart, Matrix.mul_assoc, hq]
  unfold isometryFactor
  rw [dif_pos hX', dif_pos hX]
  change (isometryGroupEquiv A _).symm (P.symm ⟨integralPart A (A.subtype.mapMatrix V * X), hX'.2⟩).1 =
    v * (isometryGroupEquiv A _).symm q.1
  rw [hq']
  apply Subtype.ext
  apply Units.ext
  change ((g'.property.1.unit : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) =
    V * ((q.1.property.1.unit : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
  rw [IsUnit.unit_spec, IsUnit.unit_spec]

/-- The integral Gram tube is closed when the congruence ideal `(π^j)` is open in `A`. -/
theorem isClosed_integralTubeSet (hopen : IsOpen {a : A | π ^ j ∣ a})
    (G : Matrix (Fin n) (Fin n) A) : IsClosed (integralTubeSet A G π j : Set M) := by
  have hAc : IsCompact (A : Set K) := isCompact_iff_compactSpace.mpr (by assumption)
  have hAcl : IsClosed (A : Set K) := hAc.isClosed
  let Int : Set M := {X | ∀ a b, X a b ∈ A}
  have hInt : IsClosed Int := by
    have heq : Int = ⋂ a : Fin n, ⋂ b : Fin n, (fun X : M => X a b) ⁻¹' (A : Set K) := by
      ext X
      simp [Int]
    rw [heq]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      hAcl.preimage ((continuous_apply b).comp (continuous_apply a))
  have hD : IsClosed {a : A | π ^ j ∣ a} := by
    have hset : {a : A | π ^ j ∣ a} = ((Ideal.span {π ^ j}).toAddSubgroup : Set A) := by
      ext a
      simp only [Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_toAddSubgroup,
        Ideal.mem_span_singleton]
    rw [hset] at hopen ⊢
    exact AddSubgroup.isClosed_of_isOpen _ hopen
  let r : Int → Matrix (Fin n) (Fin n) A := fun x => integralPart A x.1
  have hr : Continuous r := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    have hfun : (fun x : Int => r x a b) = fun x => ⟨x.1 a b, x.2 a b⟩ := by
      funext x
      show (if h : x.1 a b ∈ A then (⟨x.1 a b, h⟩ : A) else 0) = ⟨x.1 a b, x.2 a b⟩
      rw [dif_pos (x.2 a b)]
    rw [hfun]
    exact Continuous.subtype_mk (continuous_subtype_val.matrix_elem a b) _
  let C : Set Int := {x | ∀ p : Upper n,
    π ^ j ∣ ((r x).transpose * G * r x - G) p.val.1 p.val.2}
  have hC : IsClosed C := by
    have heq : C = ⋂ p : Upper n, (fun x : Int =>
        ((r x).transpose * G * r x - G) p.val.1 p.val.2) ⁻¹' {a : A | π ^ j ∣ a} := by
      ext x
      simp [C]
    rw [heq]
    exact isClosed_iInter fun p => hD.preimage ((continuous_apply p.val.2).comp
      ((continuous_apply p.val.1).comp
        (((hr.matrix_transpose.matrix_mul continuous_const).matrix_mul hr).sub
          continuous_const)))
  have hT : (integralTubeSet A G π j : Set M) = Subtype.val '' C := by
    ext X
    constructor
    · intro hX
      exact ⟨⟨X, hX.1⟩, hX.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
  rw [hT]
  exact hInt.isClosedMap_subtype_val _ hC

/-- The isometry factor is measurable. -/
theorem measurable_isometryFactor (hopen : IsOpen {a : A | π ^ j ∣ a})
    [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    [BorelSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))] :
    Measurable (isometryFactor A I π hπI hπ hπm s u j hTwo hs : M → _) := by
  classical
  let T := integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j (n := n)
  have hTc : IsClosed T := isClosed_integralTubeSet A π j hopen _
  have hpw : (isometryFactor A I π hπI hπ hπm s u j hTwo hs : M → _) =
      T.piecewise (isometryFactor A I π hπI hπ hπm s u j hTwo hs) (fun _ => 1) := by
    funext X
    by_cases hX : X ∈ T
    · rw [Set.piecewise_eq_of_mem _ _ _ hX]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hX]
      unfold isometryFactor
      rw [dif_neg hX]
  rw [hpw]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hTc.measurableSet
  rw [continuousOn_iff_continuous_restrict]
  let P := gramTubeProductHomeomorph I π hπI hπ hπm s u j hTwo hs
  have hint : Continuous fun x : T => integralPart A x.1 := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    have hfun : (fun x : T => integralPart A x.1 a b) = fun x => ⟨x.1 a b, x.2.1 a b⟩ := by
      funext x
      show (if h : x.1 a b ∈ A then (⟨x.1 a b, h⟩ : A) else 0) = ⟨x.1 a b, x.2.1 a b⟩
      rw [dif_pos (x.2.1 a b)]
    rw [hfun]
    exact Continuous.subtype_mk (continuous_subtype_val.matrix_elem a b) _
  change Continuous (fun x : T => isometryFactor A I π hπI hπ hπm s u j hTwo hs x.1)
  have hrestrict : (fun x : T => isometryFactor A I π hπI hπ hπm s u j hTwo hs x.1) =
      fun x : T => (isometryGroupEquiv A _).symm (P.symm ⟨integralPart A x.1, x.2.2⟩).1 := by
    funext x
    unfold isometryFactor
    rw [dif_pos x.2]
  rw [hrestrict]
  exact (continuous_isometryGroupEquiv_symm A _).comp
    (continuous_fst.comp (P.symm.continuous.comp (Continuous.subtype_mk hint _)))

end Factor

section Fibre

variable [ProperSpace K] (A : Subring K) [IsDiscreteValuationRing A] [CompactSpace A]
  (I : Ideal A) [IsAdicComplete I A] (π : A) (hπI : π ∈ I) (hπ : π ≠ 0)
  (hπm : π ∈ IsLocalRing.maximalIdeal A) (s : Fin n → ℕ) (u : Fin n → Aˣ) (j : ℕ)
  (hTwo : IsUnit (2 : A)) (hs : ∀ t, s t < j)

/-- **Fibre measures of the isometry factor.** For a measurable set `S` inside the integral
Gram tube that is invariant under the integral isometries, the pushforward of normalized
matrix Haar restricted to `S` under the isometry factor is left invariant, and it is a
constant multiple of any Haar measure on the isometry group. -/
theorem isometryFactor_fibre_eq_smul_haar [mM : MeasurableSpace M] [bM : BorelSpace M]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (hopen : IsOpen {a : A | π ^ j ∣ a})
    [MeasurableSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    [BorelSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    (μH : Measure (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))))
    [μH.IsHaarMeasure]
    (ν : Measure M) [ν.IsAddHaarMeasure] (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (S : Set M) (hS : MeasurableSet S)
    (hST : S ⊆ integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j)
    (hSinv : ∀ (v : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))) X,
      A.subtype.mapMatrix ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X ∈ S ↔
        X ∈ S)
    (hfin : ν S ≠ ∞) :
    (Measure.map (isometryFactor A I π hπI hπ hπm s u j hTwo hs) (ν.restrict S)).IsMulLeftInvariant ∧
      ∃ c : NNReal, Measure.map (isometryFactor A I π hπI hπ hπm s u j hTwo hs) (ν.restrict S) =
        c • μH := by
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  have hinv := isMulLeftInvariant_map_restrict_of_equivariantOn
    (fun (v : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))) (X : M) =>
      A.subtype.mapMatrix ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X)
    (fun _ => (continuous_const.matrix_mul continuous_id).measurable) ν
    (fun v => map_leftMul_matrixIsometryGroup_addHaar (mM := mM) (bM := bM) A hA _ ν hν v)
    (isometryFactor A I π hπI hπ hπm s u j hTwo hs)
    (measurable_isometryFactor A I π hπI hπ hπm s u j hTwo hs hopen)
    S hS (fun v X hX => isometryFactor_mapMatrix_mul A I π hπI hπ hπm s u j hTwo hs v (hST hX))
    hSinv
  refine ⟨hinv, ?_⟩
  haveI : IsFiniteMeasure (ν.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin.lt_top⟩
  haveI : SecondCountableTopology A := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact ⟨_, matrixIsometryGroup_measure_eq_smul _ _ μH⟩

end Fibre

end LocalDensity.Odd.GramTransverseCoordinates
