import LocalDensityMass.Foundations.Unipotence.TensorAdditiveCocycle
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleBoxBounds
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleDegree

/-! Four tensor faces/flip/both unit maps equal whole polynomial
evaluations. Bounds and all reflection equations are proved for lift. -/
noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace LocalDensityMass.FiniteQuotientCocycleReflection
open PolynomialCocycleHalving
universe u
variable {k : Type u} [CommRing k] (P : Polynomial k)
abbrev Q := AdjoinRoot P
abbrev Pair := Q P ⊗[k] Q P
abbrev Triple := Pair P ⊗[k] Q P

def lineEmbed (i : Fin 2) : LineRing (R := k) →ₐ[k] PairRing (R := k) := aeval fun _ => X i

theorem lineEmbed_injective (i : Fin 2) : Function.Injective (lineEmbed (k := k) i) := by
  let pr : PairRing (R := k) →ₐ[k] LineRing (R := k) := sub (X 0) (X 0)
  have he : pr.comp (lineEmbed i) = AlgHom.id k (LineRing (R := k)) := by
    apply MvPolynomial.algHom_ext
    intro a
    fin_cases a
    fin_cases i <;> simp [pr,lineEmbed,sub]
  intro a b h
  have hh := congrArg pr h
  change (pr.comp (lineEmbed i)) a = (pr.comp (lineEmbed i)) b at hh
  simpa only [he,AlgHom.id_apply] using hh

theorem left_embed (p : PairRing (R := k)) : lineEmbed 1 (leftZero p) = sub 0 (X 1) p := by
  have he : (lineEmbed (k := k) 1).comp (sub 0 (X 0)) = sub 0 (X 1) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [lineEmbed,sub]
  exact AlgHom.congr_fun he p

theorem right_embed (p : PairRing (R := k)) : lineEmbed 0 (rightZero p) = sub (X 0) 0 p := by
  have he : (lineEmbed (k := k) 0).comp (sub (X 0) 0) = sub (X 0) 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [lineEmbed,sub]
  exact AlgHom.congr_fun he p

theorem left_bounded (n : ℕ) (p : PairRing (R := k)) (hp : p ∈ FinitePolynomialTensorLift.bounded n) :
    lineEmbed 1 (leftZero p) ∈ FinitePolynomialTensorLift.bounded n := by
  rw [left_embed]
  exact PolynomialCocycleBoxBounds.sub_bounded n p hp 0 (X 1)
    (fun j => Or.inr ⟨degreeOf_zero j,(degreeOf_le_totalDegree _ _).trans (degree_variable_le _)⟩)

theorem right_bounded (n : ℕ) (p : PairRing (R := k)) (hp : p ∈ FinitePolynomialTensorLift.bounded n) :
    lineEmbed 0 (rightZero p) ∈ FinitePolynomialTensorLift.bounded n := by
  rw [right_embed]
  exact PolynomialCocycleBoxBounds.sub_bounded n p hp (X 0) 0
    (fun j => Or.inl ⟨(degreeOf_le_totalDegree _ _).trans (degree_variable_le _),degreeOf_zero j⟩)

variable (δ : Q P →ₐ[k] Pair P) (ε : Q P →ₐ[k] k)
  (hδ : δ (AdjoinRoot.root P) = 1 ⊗ₜ[k] AdjoinRoot.root P + AdjoinRoot.root P ⊗ₜ[k] 1)
  (hε : ε (AdjoinRoot.root P) = 0)

/-- All four whole polynomial substitutions, not a monomial-only comparison. -/
theorem yz_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.yz (FinitePolynomialTensorLift.evaluate P p) =
      FinitePolynomialCubeLift.evaluate P (sub (X 1) (X 2) p) := by
  have he : TensorAdditiveCocycle.yz.comp (FinitePolynomialTensorLift.evaluate P) =
      (FinitePolynomialCubeLift.evaluate P).comp (sub (X 1) (X 2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.yz,FinitePolynomialTensorLift.evaluate,
      FinitePolynomialCubeLift.evaluate,sub,Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun he p

include hδ in
theorem addZ_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.addZ δ (FinitePolynomialTensorLift.evaluate P p) =
      FinitePolynomialCubeLift.evaluate P (sub (X 0 + X 1) (X 2) p) := by
  have he : (TensorAdditiveCocycle.addZ δ).comp (FinitePolynomialTensorLift.evaluate P) =
      (FinitePolynomialCubeLift.evaluate P).comp (sub (X 0 + X 1) (X 2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.addZ,FinitePolynomialTensorLift.evaluate,
      FinitePolynomialCubeLift.evaluate,sub,hδ,Algebra.TensorProduct.one_def,TensorProduct.add_tmul,add_comm]
  exact AlgHom.congr_fun he p

include hδ in
theorem xAdd_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.xAdd δ (FinitePolynomialTensorLift.evaluate P p) =
      FinitePolynomialCubeLift.evaluate P (sub (X 0) (X 1 + X 2) p) := by
  have he : (TensorAdditiveCocycle.xAdd δ).comp (FinitePolynomialTensorLift.evaluate P) =
      (FinitePolynomialCubeLift.evaluate P).comp (sub (X 0) (X 1 + X 2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.xAdd,FinitePolynomialTensorLift.evaluate,
      FinitePolynomialCubeLift.evaluate,sub,hδ,Algebra.TensorProduct.one_def,TensorProduct.tmul_add,add_comm]
  exact AlgHom.congr_fun he p

theorem xy_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.xy (FinitePolynomialTensorLift.evaluate P p) =
      FinitePolynomialCubeLift.evaluate P (sub (X 0) (X 1) p) := by
  have he : TensorAdditiveCocycle.xy.comp (FinitePolynomialTensorLift.evaluate P) =
      (FinitePolynomialCubeLift.evaluate P).comp (sub (X 0) (X 1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.xy,FinitePolynomialTensorLift.evaluate,
      FinitePolynomialCubeLift.evaluate,sub]
  exact AlgHom.congr_fun he p

include hδ in
theorem defect_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.defect δ (FinitePolynomialTensorLift.evaluate P p) =
      FinitePolynomialCubeLift.evaluate P (PolynomialCocycleHalving.defect p) := by
  simp only [TensorAdditiveCocycle.defect,PolynomialCocycleHalving.defect,_root_.map_sub,map_add,
    yz_evaluate,addZ_evaluate P δ hδ,xAdd_evaluate P δ hδ,xy_evaluate]

theorem flip_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.flip (FinitePolynomialTensorLift.evaluate P p) =
      FinitePolynomialTensorLift.evaluate P (swap p) := by
  have he : TensorAdditiveCocycle.flip.comp (FinitePolynomialTensorLift.evaluate P) =
      (FinitePolynomialTensorLift.evaluate P).comp (sub (X 1) (X 0)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.flip,FinitePolynomialTensorLift.evaluate,sub]
  exact AlgHom.congr_fun he p

include hε in
theorem left_evaluate (p : PairRing (R := k)) :
    FinitePolynomialTensorLift.evaluate P (lineEmbed 1 (leftZero p)) =
      Algebra.TensorProduct.includeRight (TensorAdditiveCocycle.leftUnit ε (FinitePolynomialTensorLift.evaluate P p)) := by
  rw [left_embed]
  have he : (FinitePolynomialTensorLift.evaluate P).comp (sub 0 (X 1)) =
      Algebra.TensorProduct.includeRight.comp
        ((TensorAdditiveCocycle.leftUnit ε).comp (FinitePolynomialTensorLift.evaluate P)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.leftUnit,FinitePolynomialTensorLift.evaluate,
      sub,hε,Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun he p

include hε in
theorem right_evaluate (p : PairRing (R := k)) :
    FinitePolynomialTensorLift.evaluate P (lineEmbed 0 (rightZero p)) =
      (Algebra.TensorProduct.includeLeft : Q P →ₐ[k] Pair P) (TensorAdditiveCocycle.rightUnit ε (FinitePolynomialTensorLift.evaluate P p)) := by
  rw [right_embed]
  have he : (FinitePolynomialTensorLift.evaluate P).comp (sub (X 0) 0) =
      (Algebra.TensorProduct.includeLeft : Q P →ₐ[k] Pair P).comp
        ((TensorAdditiveCocycle.rightUnit ε).comp (FinitePolynomialTensorLift.evaluate P)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.rightUnit,FinitePolynomialTensorLift.evaluate,
      sub,hε,Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun he p

def PolynomialNormalized (p : PairRing (R := k)) : Prop :=
  PolynomialCocycleHalving.defect p = 0 ∧ swap p = p ∧ leftZero p = 0 ∧ rightZero p = 0

variable (hP : P.Monic)

include hδ in
theorem defect_lift (z : Pair P) : TensorAdditiveCocycle.defect δ z = 0 ↔
    PolynomialCocycleHalving.defect (FinitePolynomialTensorLift.lift P hP z) = 0 := by
  have he := defect_evaluate P δ hδ (FinitePolynomialTensorLift.lift P hP z)
  rw [FinitePolynomialTensorLift.evaluate_lift] at he
  rw [he]
  exact PolynomialCocycleBoxBounds.lift_defect_reflection P hP z

theorem flip_lift (z : Pair P) : TensorAdditiveCocycle.flip z = z ↔
    swap (FinitePolynomialTensorLift.lift P hP z) = FinitePolynomialTensorLift.lift P hP z := by
  let p := FinitePolynomialTensorLift.lift P hP z
  have he := flip_evaluate P p
  rw [FinitePolynomialTensorLift.evaluate_lift] at he
  have hb := FinitePolynomialTensorLift.lift_bounded P hP z
  have hs := PolynomialCocycleBoxBounds.swap_bounded P.natDegree p hb
  constructor
  · intro hz
    apply (FinitePolynomialTensorLift.evaluate_eq_iff P hP _ _ hs hb).mp
    rw [← he,hz,FinitePolynomialTensorLift.evaluate_lift]
  · intro hp
    rw [he,hp,FinitePolynomialTensorLift.evaluate_lift]

include hε in
theorem left_lift (z : Pair P) : TensorAdditiveCocycle.leftUnit ε z = 0 ↔
    leftZero (FinitePolynomialTensorLift.lift P hP z) = 0 := by
  let p := FinitePolynomialTensorLift.lift P hP z
  have he := left_evaluate P ε hε p
  rw [FinitePolynomialTensorLift.evaluate_lift] at he
  have hb := left_bounded P.natDegree p (FinitePolynomialTensorLift.lift_bounded P hP z)
  constructor
  · intro hz
    have hv : FinitePolynomialTensorLift.evaluate P (lineEmbed 1 (leftZero p)) = 0 := by rw [he,hz,map_zero]
    have hp := (FinitePolynomialTensorLift.evaluate_zero_iff P hP _ hb).mp hv
    exact lineEmbed_injective 1 (hp.trans (map_zero (lineEmbed 1)).symm)
  · intro hp
    have hv : Algebra.TensorProduct.includeRight (TensorAdditiveCocycle.leftUnit ε z) = (0 : Pair P) := by
      rw [← he,hp,map_zero,map_zero]
    have hh := congrArg (TensorAdditiveCocycle.leftUnit ε) hv
    simpa [TensorAdditiveCocycle.leftUnit,Algebra.TensorProduct.productMap_apply_tmul] using hh

include hε in
theorem right_lift (z : Pair P) : TensorAdditiveCocycle.rightUnit ε z = 0 ↔
    rightZero (FinitePolynomialTensorLift.lift P hP z) = 0 := by
  let p := FinitePolynomialTensorLift.lift P hP z
  have he := right_evaluate P ε hε p
  rw [FinitePolynomialTensorLift.evaluate_lift] at he
  have hb := right_bounded P.natDegree p (FinitePolynomialTensorLift.lift_bounded P hP z)
  constructor
  · intro hz
    have hv : FinitePolynomialTensorLift.evaluate P (lineEmbed 0 (rightZero p)) = 0 := by rw [he,hz,map_zero]
    have hp := (FinitePolynomialTensorLift.evaluate_zero_iff P hP _ hb).mp hv
    exact lineEmbed_injective 0 (hp.trans (map_zero (lineEmbed 0)).symm)
  · intro hp
    have hv : (Algebra.TensorProduct.includeLeft : Q P →ₐ[k] Pair P) (TensorAdditiveCocycle.rightUnit ε z) = (0 : Pair P) := by
      rw [← he,hp,map_zero,map_zero]
    have hh := congrArg (TensorAdditiveCocycle.rightUnit ε) hv
    simpa [TensorAdditiveCocycle.rightUnit,Algebra.TensorProduct.productMap_apply_tmul] using hh

include hδ hε in
theorem normalized_lift (z : Pair P) : TensorAdditiveCocycle.Normalized δ ε z ↔
    PolynomialNormalized (FinitePolynomialTensorLift.lift P hP z) := by
  simp only [TensorAdditiveCocycle.Normalized,PolynomialNormalized,defect_lift P δ hδ hP,
    flip_lift P hP,left_lift P ε hε hP,right_lift P ε hε hP]

include hδ hε hP in
/-- Lift and bounds. Only the tensor cocycle equations are input. -/
theorem exists_unique (z : Pair P) (hz : TensorAdditiveCocycle.Normalized δ ε z) :
    ∃! p : PairRing (R := k), p ∈ FinitePolynomialTensorLift.bounded P.natDegree ∧
      FinitePolynomialTensorLift.evaluate P p = z ∧ PolynomialNormalized p := by
  refine ⟨FinitePolynomialTensorLift.lift P hP z,⟨FinitePolynomialTensorLift.lift_bounded P hP z,
    FinitePolynomialTensorLift.evaluate_lift P hP z,(normalized_lift P δ ε hδ hε hP z).mp hz⟩,?_⟩
  intro p hp
  exact FinitePolynomialTensorLift.lift_unique P hP z p hp.1 hp.2.1
end LocalDensityMass.FiniteQuotientCocycleReflection
