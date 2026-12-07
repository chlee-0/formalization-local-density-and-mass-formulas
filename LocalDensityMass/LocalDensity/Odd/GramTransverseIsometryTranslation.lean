import LocalDensityMass.LocalDensity.Basic.LinearHaarLatticeIndex
import LocalDensityMass.LocalDensity.Odd.GramTransverseProductIndex
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Left translation by an integral isometry with integral inverse preserves
normalized matrix Haar and the literal Gram-error pushforward. This is the
translation step of the global Borel comparison: every integral isometry
moves a chart neighbourhood without changing its Gram-error marginal. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

private theorem mem_targetLattice_iff (A : Subring K) (X : M) :
    X ∈ gramTubeTargetLattice n A ↔ ∀ a b, X a b ∈ A := by
  rw [gramTubeTargetLattice, AddSubgroup.mem_map]
  constructor
  · rintro ⟨Y, _, rfl⟩
    exact fun a b => (Y a b).property
  · intro hX
    exact ⟨(fun a b => ⟨X a b, hX a b⟩ : Matrix (Fin n) (Fin n) A), AddSubgroup.mem_top _, rfl⟩

private theorem isOpen_targetLattice (A : Subring K) (hA : IsOpen (A : Set K)) :
    IsOpen (gramTubeTargetLattice n A : Set M) := by
  have hset : (gramTubeTargetLattice n A : Set M) =
      ⋂ i : Fin n, ⋂ j : Fin n, (fun X : M => X i j) ⁻¹' (A : Set K) := by
    ext X
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, mem_targetLattice_iff]
  rw [hset]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    hA.preimage ((continuous_apply j).comp (continuous_apply i))

private theorem mul_integral (A : Subring K) {g X : M}
    (hg : ∀ a b, g a b ∈ A) (hX : ∀ a b, X a b ∈ A) : ∀ a b, (g * X) a b ∈ A := by
  intro a b
  rw [Matrix.mul_apply]
  exact A.sum_mem fun c _ => A.mul_mem (hg a c) (hX c b)

/-- Left multiplication by an invertible matrix, as a topological additive equivalence. -/
def leftMulContinuousAddEquiv (g h : M) (hgh : g * h = 1) (hhg : h * g = 1) : M ≃ₜ+ M where
  toFun X := g * X
  invFun X := h * X
  left_inv X := by
    show h * (g * X) = X
    rw [← Matrix.mul_assoc, hhg, Matrix.one_mul]
  right_inv X := by
    show g * (h * X) = X
    rw [← Matrix.mul_assoc, hgh, Matrix.one_mul]
  map_add' X Y := Matrix.mul_add g X Y
  continuous_toFun := continuous_const.matrix_mul continuous_id
  continuous_invFun := continuous_const.matrix_mul continuous_id

variable [ProperSpace K]

/-- Left multiplication by an integral matrix with integral inverse preserves
the Haar measure that gives the integral matrix lattice mass one. -/
theorem map_leftMul_addHaar_eq [mM : MeasurableSpace M] [bM : BorelSpace M]
    (A : Subring K) (hA : IsOpen (A : Set K)) (ν : Measure M) [ν.IsAddHaarMeasure]
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (g h : M) (hgh : g * h = 1) (hhg : h * g = 1)
    (hgA : ∀ a b, g a b ∈ A) (hhA : ∀ a b, h a b ∈ A) :
    ν.map (fun X : M => g * X) = ν := by
  let e := leftMulContinuousAddEquiv g h hgh hhg
  haveI : LocallyCompactSpace M := by
    change LocallyCompactSpace (Fin n → Fin n → K)
    infer_instance
  haveI : SecondCountableTopology M := by
    change SecondCountableTopology (Fin n → Fin n → K)
    infer_instance
  change ν.map e = ν
  letI : (ν.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map ν
  have hcmp : ν.map e = Measure.addHaarScalarFactor (ν.map e) ν • ν :=
    Measure.isAddLeftInvariant_eq_smul (ν.map e) ν
  have hQ := isOpen_targetLattice (n := n) A hA
  have hpre : (e : M → M) ⁻¹' (gramTubeTargetLattice n A : Set M) =
      (gramTubeTargetLattice n A : Set M) := by
    ext X
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_targetLattice_iff,
      mem_targetLattice_iff]
    change (∀ a b, (g * X) a b ∈ A) ↔ ∀ a b, X a b ∈ A
    constructor
    · intro hgX
      have hX : X = h * (g * X) := by rw [← Matrix.mul_assoc, hhg, Matrix.one_mul]
      rw [hX]
      exact mul_integral A hhA hgX
    · exact mul_integral A hgA
  have he : Measurable (e : M → M) := e.continuous.measurable
  have hmass : ν.map e (gramTubeTargetLattice n A : Set M) = 1 := by
    rw [Measure.map_apply he hQ.measurableSet, hpre, hν]
  have hfac : Measure.addHaarScalarFactor (ν.map e) ν = 1 := by
    have h2 : (Measure.addHaarScalarFactor (ν.map e) ν : ℝ≥0∞) *
        ν (gramTubeTargetLattice n A : Set M) = 1 := by
      rw [hcmp] at hmass
      exact hmass
    rw [hν, mul_one] at h2
    exact ENNReal.coe_eq_one.mp h2
  rw [hcmp, hfac, one_smul]

/-- A measurable function invariant under left multiplication by such a matrix
has the same pushforward from the restriction to a set and to its translate. -/
theorem map_restrict_leftMul_image_eq [mM : MeasurableSpace M] [bM : BorelSpace M]
    {β : Type*} [MeasurableSpace β]
    (A : Subring K) (hA : IsOpen (A : Set K)) (ν : Measure M) [ν.IsAddHaarMeasure]
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (g h : M) (hgh : g * h = 1) (hhg : h * g = 1)
    (hgA : ∀ a b, g a b ∈ A) (hhA : ∀ a b, h a b ∈ A)
    (F : M → β) (hF : Measurable F) (hFg : ∀ X, F (g * X) = F X) (S : Set M) :
    Measure.map F (ν.restrict ((fun X : M => g * X) '' S)) = Measure.map F (ν.restrict S) := by
  let e : M ≃ᵐ M := (leftMulContinuousAddEquiv g h hgh hhg).toHomeomorph.toMeasurableEquiv
  have hpres : ν.map e = ν := map_leftMul_addHaar_eq A hA ν hν g h hgh hhg hgA hhA
  have himage : (fun X : M => g * X) '' S = e '' S := rfl
  have hrestrict : ν.restrict (e '' S) = (ν.restrict S).map e :=
    calc ν.restrict (e '' S) = (ν.map e).restrict (e '' S) := by rw [hpres]
      _ = (ν.restrict (e ⁻¹' (e '' S))).map e := e.restrict_map ν _
      _ = (ν.restrict S).map e := by rw [e.injective.preimage_image]
  have hcomp : F ∘ e = F := funext fun X => hFg X
  rw [himage, hrestrict, Measure.map_map hF e.measurable, hcomp]

/-- Left translation by an integral isometry of `G` with integral inverse
preserves the literal upper Gram-error pushforward of normalized Haar. -/
theorem map_restrict_leftMul_isometry_gramError [mM : MeasurableSpace M] [bM : BorelSpace M]
    [mV : MeasurableSpace (Upper n → K)] [bV : @BorelSpace (Upper n → K) _ mV]
    (A : Subring K) (hA : IsOpen (A : Set K)) (ν : Measure M) [ν.IsAddHaarMeasure]
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (G g h : M) (hg : g.transpose * G * g = G) (hgh : g * h = 1) (hhg : h * g = 1)
    (hgA : ∀ a b, g a b ∈ A) (hhA : ∀ a b, h a b ∈ A) (S : Set M) :
    let gramError : M → (Upper n → K) := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
    Measure.map gramError (ν.restrict ((fun X : M => g * X) '' S)) =
      Measure.map gramError (ν.restrict S) := by
  dsimp only
  have hc : Continuous (fun X : M => X.transpose * G * X - G) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).sub continuous_const
  have hcont : Continuous
      (fun X : M => fun t : Upper n => (X.transpose * G * X - G) t.val.1 t.val.2) :=
    continuous_pi fun t => hc.matrix_elem t.val.1 t.val.2
  have hinv : ∀ X : M,
      (fun t : Upper n => ((g * X).transpose * G * (g * X) - G) t.val.1 t.val.2) =
        (fun t : Upper n => (X.transpose * G * X - G) t.val.1 t.val.2) := by
    intro X
    have hX : (g * X).transpose * G * (g * X) = X.transpose * G * X := by
      rw [Matrix.transpose_mul]
      calc X.transpose * g.transpose * G * (g * X) =
            X.transpose * (g.transpose * G * g) * X := by simp only [Matrix.mul_assoc]
        _ = X.transpose * G * X := by rw [hg]
    simp only [hX]
  exact map_restrict_leftMul_image_eq A hA ν hν g h hgh hhg hgA hhA
    (fun X : M => fun t : Upper n => (X.transpose * G * X - G) t.val.1 t.val.2)
    hcont.measurable hinv S

end LocalDensity.Odd.GramTransverseCoordinates
