import LocalDensityMass.Foundations.Representations.AlternatingLineStabilizer
import LocalDensityMass.Lattice.LoweringBasisExtensionBasic
import LocalDensityMass.Foundations.LinearAlgebra.MatrixConjugationBasic
import LocalDensityMass.Foundations.HopfAlgebras.CoactionTriangularMatrices

/-! A base-field basis adapted to a finite subspace, its whole
scalar image, and its ordered alternating line in the existing tensor model. -/
noncomputable section
open Module
open scoped TensorProduct BigOperators
universe u
namespace LocalDensityMass.AdaptedSubspace
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  [Module.Finite k V] {n : ℕ}

/-- Ordinary adapted linear coordinates of the same subspace. The constructor
below derives all fields from a complement. -/
structure Data (W : Submodule k V) (n : ℕ) where
  basis : Basis (Fin n) k V
  subBasis : Basis (Fin (Module.finrank k W)) k W
  tuple : FiniteTensorMatrix.Index n (Module.finrank k W)
  injective : Function.Injective tuple
  adapted : ∀ a, basis (tuple a) = (subBasis a).val

/-- Complements construct adapted coordinates without a supplied
adapted-basis or subspace-stability certificate. -/
theorem exists_data (b : Basis (Fin n) k V) (W : Submodule k V) : Nonempty (Data W n) := by
  classical
  let w := Module.finBasis k W
  obtain ⟨m,c,hc⟩ := LoweringBasis.extend_basis (show W ≤ ⊤ from le_top) w
  let c' := c.map (Submodule.topEquiv : (⊤ : Submodule k V) ≃ₗ[k] V)
  have hn : Module.finrank k W + m = n := by
    have h₁ := Module.finrank_eq_card_basis c'
    have h₂ := Module.finrank_eq_card_basis b
    simpa only [Fintype.card_fin] using h₁.symm.trans h₂
  let e := finCongr hn
  refine ⟨⟨c'.reindex e,w,fun a => e (a.castAdd m),?_,?_⟩⟩
  · exact e.injective.comp (Fin.castAdd_injective _ m)
  · intro a
    simpa only [c',Basis.reindex_apply,Equiv.symm_apply_apply,Basis.map_apply,
      Submodule.topEquiv_apply] using hc a

/-- Adapted coordinates at the ambient rank. -/
def data (b : Basis (Fin n) k V) (W : Submodule k V) : Data W n :=
  Classical.choice (exists_data b W)

omit [Module.Finite k V]
variable {W : Submodule k V} (a : Data W n)
  (T : Type u) [CommRing T] [Algebra k T]
/-- Whole scalar inclusion of the subspace. -/
def scalarInclusion : T ⊗[k] W →ₗ[T] T ⊗[k] V := TensorProduct.AlgebraTensorModule.lTensor T T W.subtype

/-- Each scalar subspace basis vector is the retained ambient basis
vector, over every algebra including zero and nonreduced algebras. -/
theorem scalarInclusion_basis (i : Fin (Module.finrank k W)) :
    scalarInclusion (W := W) T ((a.subBasis.baseChange T) i) = (a.basis.baseChange T) (a.tuple i) := by
  simp only [Basis.baseChange_apply]
  change (1 : T) ⊗ₜ[k] (a.subBasis i).val = 1 ⊗ₜ[k] a.basis (a.tuple i)
  rw [a.adapted]

/-- Whole scalar coordinates of every subspace vector. -/
theorem scalarInclusion_coordinates (y : T ⊗[k] W) :
    (a.basis.baseChange T).equivFun (scalarInclusion (W := W) T y) =
      ∑ i, ((a.subBasis.baseChange T).repr y i) • (Pi.single (a.tuple i) (1 : T) : Fin n → T) := by
  classical
  calc
    _ = (a.basis.baseChange T).equivFun (scalarInclusion (W := W) T
        (∑ i, ((a.subBasis.baseChange T).repr y i) • (a.subBasis.baseChange T) i)) :=
      congrArg (fun z => (a.basis.baseChange T).equivFun (scalarInclusion (W := W) T z))
        ((a.subBasis.baseChange T).sum_repr y).symm
    _ = _ := by
      simp only [map_sum,map_smul,scalarInclusion_basis,Basis.equivFun_apply,Basis.repr_self]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      funext r
      simp [Finsupp.single_apply,Pi.single_apply,eq_comm]

/-- Exact whole image of T tensor W in the adapted scalar coordinates. -/
theorem scalarRange_iff (z : T ⊗[k] V) :
    z ∈ LinearMap.range (scalarInclusion (W := W) T) ↔
      (a.basis.baseChange T).equivFun z ∈ FiniteTensorMatrix.coordinateSpace a.tuple := by
  classical
  constructor
  · rintro ⟨y,rfl⟩ r hr
    rw [scalarInclusion_coordinates]
    simp only [Finset.sum_apply,Pi.smul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [Pi.single_eq_of_ne (fun hi => hr ⟨i,hi.symm⟩),smul_zero]
  · intro hz
    refine ⟨∑ i, ((a.basis.baseChange T).repr z (a.tuple i)) • (a.subBasis.baseChange T) i,?_⟩
    apply (a.basis.baseChange T).equivFun.injective
    simp only [map_sum,map_smul,scalarInclusion_basis]
    funext r
    simp only [Finset.sum_apply,Pi.smul_apply,Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply]
    by_cases hr : r ∈ Set.range a.tuple
    · obtain ⟨i,rfl⟩ := hr
      simp [a.injective.eq_iff]
    · rw [show (a.basis.baseChange T).repr z r = 0 from hz r hr]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun hi => hr ⟨i,hi⟩),smul_zero]

variable (b : Basis (Fin n) k V)
/-- Forward change of scalar coordinates from the adapted basis to
 the finite representation basis. -/
def forwardBasis : Matrix (Fin n) (Fin n) T :=
  (LinearMap.toMatrix a.basis b LinearMap.id).map (algebraMap k T)
def backwardBasis : Matrix (Fin n) (Fin n) T :=
  (LinearMap.toMatrix b a.basis LinearMap.id).map (algebraMap k T)

/-- The two scalar coordinate arrays are mutually inverse. -/
theorem forward_backward : forwardBasis a T b * backwardBasis a T b = 1 := by
  rw [forwardBasis,backwardBasis,← Matrix.map_mul,← LinearMap.toMatrix_comp]
  simp only [LinearMap.id_comp,LinearMap.toMatrix_id]
  exact Matrix.map_one _ (map_zero _) (map_one _)
theorem backward_forward : backwardBasis a T b * forwardBasis a T b = 1 :=
  by
    rw [backwardBasis,forwardBasis,← Matrix.map_mul,← LinearMap.toMatrix_comp]
    simp only [LinearMap.id_comp,LinearMap.toMatrix_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The ordered alternating vector transported to the same tensor
 coordinates, rather than a detached exterior space. -/
def scalarVector : FiniteTensorMatrix.Index n (Module.finrank k W) → T :=
  (FiniteTensorMatrix.power _ (forwardBasis a T b)).mulVec (FiniteTensorMatrix.alternating a.tuple)

/-- A retained linear coordinate after inverse basis change is one. -/
theorem scalarVector_primitive :
    (FiniteTensorMatrix.power _ (backwardBasis a T b)).mulVec (scalarVector a T b) a.tuple = 1 := by
  rw [scalarVector,Matrix.mulVec_mulVec,← FiniteTensorMatrix.power_mul,backward_forward,
    FiniteTensorMatrix.power_one,Matrix.one_mulVec]
  exact FiniteTensorMatrix.alternating_self a.tuple a.injective

/-- Full scalar operator in the adapted coordinates. -/
def adaptedMatrix (M : Matrix (Fin n) (Fin n) T) : Matrix (Fin n) (Fin n) T :=
  backwardBasis a T b * M * forwardBasis a T b

/-- Whole scalar subspace preservation is literally coordinate preservation
by the adapted matrix of the same action. -/
theorem scalarStable_iff (M : Matrix (Fin n) (Fin n) T) :
    (∀ z ∈ LinearMap.range (scalarInclusion (W := W) T),
      Matrix.toLin (b.baseChange T) (b.baseChange T) M z ∈
        LinearMap.range (scalarInclusion (W := W) T)) ↔
    ∀ x ∈ FiniteTensorMatrix.coordinateSpace (R := T) a.tuple,
      (adaptedMatrix a T b M).mulVec x ∈ FiniteTensorMatrix.coordinateSpace a.tuple := by
  have he : adaptedMatrix a T b M = LinearMap.toMatrix
      (a.basis.baseChange T) (a.basis.baseChange T)
      (Matrix.toLin (b.baseChange T) (b.baseChange T) M) := by
    change LoweringBasis.conjugate b a.basis T M = _
    simpa only [LinearMap.toMatrix_toLin] using
      LoweringBasis.conjugate_scalar_matrix b a.basis T
        (Matrix.toLin (b.baseChange T) (b.baseChange T) M)
  rw [he]
  constructor
  · intro h x hx
    let z := (a.basis.baseChange T).equivFun.symm x
    have hz : z ∈ LinearMap.range (scalarInclusion (W := W) T) :=
      (scalarRange_iff a T z).mpr (by
        change (a.basis.baseChange T).equivFun ((a.basis.baseChange T).equivFun.symm x) ∈ _
        rw [LinearEquiv.apply_symm_apply]
        exact hx)
    have hh := (scalarRange_iff a T _).mp (h z hz)
    have hzcoord : (a.basis.baseChange T).equivFun z = x :=
      (a.basis.baseChange T).equivFun.apply_symm_apply x
    rw [← hzcoord]
    simpa only [Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr] using hh
  · intro h z hz
    apply (scalarRange_iff a T _).mpr
    have hh := h ((a.basis.baseChange T).equivFun z) ((scalarRange_iff a T z).mp hz)
    simpa only [Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr] using hh

/-- The same transported alternating vector has exactly the whole scalar
W stabilizer under every matrix action with its inverse. -/
theorem scalarVector_line_iff (M N : Matrix (Fin n) (Fin n) T) (hNM : N*M=1) :
    (∃ c : T, (FiniteTensorMatrix.power _ M).mulVec (scalarVector a T b) =
      c • scalarVector a T b) ↔
    ∀ z ∈ LinearMap.range (scalarInclusion (W := W) T),
      Matrix.toLin (b.baseChange T) (b.baseChange T) M z ∈
        LinearMap.range (scalarInclusion (W := W) T) := by
  rw [scalarVector,FiniteTensorMatrix.transported_line_iff M _ _
    (forward_backward a T b) (backward_forward a T b),scalarStable_iff]
  apply FiniteTensorMatrix.alternating_line_iff_coordinateSpace
    (adaptedMatrix a T b M) (adaptedMatrix a T b N) _ a.tuple a.injective
  simp only [adaptedMatrix]
  calc
    _ = backwardBasis a T b * N * (forwardBasis a T b * backwardBasis a T b) * M *
        forwardBasis a T b := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [forward_backward]; simp only [Matrix.mul_one,Matrix.mul_assoc,hNM,
      backward_forward]


/-- These are scalar extensions of ONE base-field tensor vector. -/
theorem scalarVector_base (i : FiniteTensorMatrix.Index n (Module.finrank k W)) :
    algebraMap k T (scalarVector a k b i) = scalarVector a T b i := by
  classical
  simp only [scalarVector,Matrix.mulVec,dotProduct,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [FiniteTensorMatrix.alternating_map]
  congr 1
  simp only [FiniteTensorMatrix.power,forwardBasis,Matrix.map_apply,map_prod,
    Algebra.algebraMap_self,RingHom.id_apply]

/-- The ordered primitive vector is nonzero over the base field. -/
theorem scalarVector_ne_zero : scalarVector a k b ≠ 0 := by
  intro h
  have hp := scalarVector_primitive a k b
  rw [h,Matrix.mulVec_zero] at hp
  exact zero_ne_one hp


/-- Inverse action and the primitive scalar coordinate make every
line scalar a unit over any receiving ring. -/
theorem scalarVector_scalar_isUnit (M N : Matrix (Fin n) (Fin n) T) (hNM : N*M=1)
    (c : T) (hc : (FiniteTensorMatrix.power _ M).mulVec (scalarVector a T b) =
      c • scalarVector a T b) : IsUnit c := by
  have hi : (FiniteTensorMatrix.power (Module.finrank k W) N).mulVec
      ((FiniteTensorMatrix.power _ M).mulVec (scalarVector a T b)) = scalarVector a T b := by
    rw [Matrix.mulVec_mulVec,← FiniteTensorMatrix.power_mul,hNM,
      FiniteTensorMatrix.power_one,Matrix.one_mulVec]
  have h := congrArg (fun z => (FiniteTensorMatrix.power (Module.finrank k W)
      (backwardBasis a T b)).mulVec ((FiniteTensorMatrix.power _ N).mulVec z) a.tuple) hc
  change (FiniteTensorMatrix.power _ (backwardBasis a T b)).mulVec
      ((FiniteTensorMatrix.power _ N).mulVec ((FiniteTensorMatrix.power _ M).mulVec
        (scalarVector a T b))) a.tuple =
    (FiniteTensorMatrix.power _ (backwardBasis a T b)).mulVec
      ((FiniteTensorMatrix.power _ N).mulVec (c • scalarVector a T b)) a.tuple at h
  rw [hi,scalarVector_primitive,Matrix.mulVec_smul,Matrix.mulVec_smul,Pi.smul_apply,
    smul_eq_mul] at h
  exact isUnit_iff_exists_inv.mpr ⟨_,h.symm⟩

/-- The primitive scalar coordinate makes the line scalar unique over every
receiving ring, including the zero ring. -/
theorem scalarVector_scalar_unique (c e : T)
    (h : c • scalarVector a T b = e • scalarVector a T b) : c = e := by
  have he := congrArg (fun z => (FiniteTensorMatrix.power (Module.finrank k W)
    (backwardBasis a T b)).mulVec z a.tuple) h
  change (FiniteTensorMatrix.power _ (backwardBasis a T b)).mulVec
      (c • scalarVector a T b) a.tuple =
    (FiniteTensorMatrix.power _ (backwardBasis a T b)).mulVec
      (e • scalarVector a T b) a.tuple at he
  simpa only [Matrix.mulVec_smul,Pi.smul_apply,scalarVector_primitive,smul_eq_mul,mul_one] using he

end LocalDensityMass.AdaptedSubspace
