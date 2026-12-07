import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteQuotientCocycleReflection
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

/-! Whole literal Ga tensor coordinates and polynomial cocycle reflection.
No boundedness,field,reducedness or supplied coordinate equivalence. -/
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.GaPolynomialTensorCocycle
open PolynomialCocycleHalving
universe u
variable {k : Type u} [CommRing k]
abbrev Q := AdditiveGroupScheme.Ring k
abbrev Pair := Q (k := k) ⊗[k] Q (k := k)
abbrev Triple := Pair (k := k) ⊗[k] Q (k := k)
abbrev r : Q (k := k) := AdditiveGroupScheme.coordinate k

def lineInto {n : ℕ} (i : Fin n) : Q (k := k) →ₐ[k] MvPolynomial (Fin n) k := aeval fun _ => X i

def evaluate : PairRing (R := k) →ₐ[k] Pair (k := k) :=
  aeval fun i : Fin 2 => if i=0 then (r (k := k)) ⊗ₜ[k] 1 else 1 ⊗ₜ[k] (r (k := k))

def inverse : Pair (k := k) →ₐ[k] PairRing (R := k) :=
  Algebra.TensorProduct.productMap ((lineInto (k := k)) 0) ((lineInto (k := k)) 1)

theorem inverse_evaluate (p : PairRing (R := k)) : (inverse (k := k)) ((evaluate (k := k)) p) = p := by
  have h : (inverse (k := k)).comp (evaluate (k := k)) = AlgHom.id k (PairRing (R := k)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [inverse,evaluate,lineInto,r,AdditiveGroupScheme.coordinate,
      Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun h p

theorem evaluate_inverse (z : Pair (k := k)) : (evaluate (k := k)) ((inverse (k := k)) z) = z := by
  have h : (evaluate (k := k)).comp inverse = AlgHom.id k (Pair (k := k)) := by
    apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext
      rintro ⟨a⟩
      cases a
      simp [inverse,evaluate,lineInto,r,AdditiveGroupScheme.coordinate,
        Algebra.TensorProduct.productMap_apply_tmul]
    · apply MvPolynomial.algHom_ext
      rintro ⟨a⟩
      cases a
      simp [inverse,evaluate,lineInto,r,AdditiveGroupScheme.coordinate,
        Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun h z

def equivalence : PairRing (R := k) ≃ₐ[k] Pair (k := k) :=
  AlgEquiv.ofAlgHom (evaluate (k := k)) (inverse (k := k))
    (by apply AlgHom.ext; intro p; exact evaluate_inverse p)
    (by apply AlgHom.ext; intro p; exact inverse_evaluate p)

theorem evaluate_injective : Function.Injective (evaluate (k := k)) :=
  fun a b h => (inverse_evaluate a).symm.trans ((congrArg (inverse (k := k)) h).trans (inverse_evaluate b))

def cubeEvaluate : TripleRing (R := k) →ₐ[k] Triple (k := k) :=
  aeval fun i : Fin 3 => if i=0 then ((r (k := k)) ⊗ₜ[k] 1) ⊗ₜ[k] 1
    else if i=1 then (1 ⊗ₜ[k] (r (k := k))) ⊗ₜ[k] 1 else (1 : (Pair (k := k))) ⊗ₜ[k] (r (k := k))

def cubeInverse : Triple (k := k) →ₐ[k] TripleRing (R := k) :=
  Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.productMap ((lineInto (k := k)) 0) ((lineInto (k := k)) 1)) ((lineInto (k := k)) 2)

theorem cubeInverse_evaluate (p : TripleRing (R := k)) : (cubeInverse (k := k)) ((cubeEvaluate (k := k)) p) = p := by
  have h : (cubeInverse (k := k)).comp (cubeEvaluate (k := k)) = AlgHom.id k (TripleRing (R := k)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [cubeInverse,cubeEvaluate,lineInto,r,AdditiveGroupScheme.coordinate,
      Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun h p

theorem cubeEvaluate_injective : Function.Injective (cubeEvaluate (k := k)) :=
  fun a b h => (cubeInverse_evaluate a).symm.trans ((congrArg (cubeInverse (k := k)) h).trans (cubeInverse_evaluate b))

local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

theorem coordinate_map : AffinePrimitiveAdditiveMap.map (k := k) (Q (k := k)) (r (k := k)) = 𝟙 _ := by
  change AffineEtaleReduction.affineMap (AffinePrimitiveAdditiveMap.coordinateMap (Q (k := k)) (r (k := k))) = 𝟙 _
  have h : AffinePrimitiveAdditiveMap.coordinateMap (Q (k := k)) (r (k := k)) = AlgHom.id k (Q (k := k)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨a⟩
    cases a
    simp [AffinePrimitiveAdditiveMap.coordinateMap,r,AdditiveGroupScheme.coordinate]
  rw [h]
  apply Over.OverMorphism.ext
  exact Spec.map_id _

local instance coordinateMonHom : IsMonHom (AffinePrimitiveAdditiveMap.map (k := k) (Q (k := k)) (r (k := k))) := by
  rw [coordinate_map]
  infer_instance

theorem delta_coordinate : AffineEtaleReduction.comultiplication (A := k) (Q (k := k)) (r (k := k)) =
    1 ⊗ₜ[k] (r (k := k)) + (r (k := k)) ⊗ₜ[k] 1 := AffinePrimitiveAdditiveMap.comul_of_isMonHom (Q (k := k)) (r (k := k))

theorem epsilon_coordinate : AffineEtaleReduction.counit (A := k) (Q (k := k)) (r (k := k)) = 0 := by
  letI := AffineHopf.hopf (k := k) (Q (k := k))
  exact AffineHopf.primitive_counit (Q (k := k)) (r (k := k))
    ((AffineHopf.primitive_iff (Q (k := k)) _).mpr (delta_coordinate (k := k)))

/-- All four whole polynomial substitutions, not a monomial-only comparison. -/
theorem yz_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.yz ((evaluate (k := k)) p) =
      (cubeEvaluate (k := k)) (sub (X 1) (X 2) p) := by
  have he : TensorAdditiveCocycle.yz.comp ((evaluate (k := k))) =
      ((cubeEvaluate (k := k))).comp (sub (X 1) (X 2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.yz,evaluate,
      cubeEvaluate,sub,Algebra.TensorProduct.productMap_apply_tmul,Algebra.TensorProduct.one_def]
  exact AlgHom.congr_fun he p

theorem addZ_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.addZ (AffineEtaleReduction.comultiplication (A := k) (Q (k := k))) ((evaluate (k := k)) p) =
      (cubeEvaluate (k := k)) (sub (X 0 + X 1) (X 2) p) := by
  have he : (TensorAdditiveCocycle.addZ (AffineEtaleReduction.comultiplication (A := k) (Q (k := k)))).comp ((evaluate (k := k))) =
      ((cubeEvaluate (k := k))).comp (sub (X 0 + X 1) (X 2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.addZ,evaluate,
      cubeEvaluate,sub,delta_coordinate,Algebra.TensorProduct.one_def,TensorProduct.add_tmul,add_comm]
  exact AlgHom.congr_fun he p

theorem xAdd_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.xAdd (AffineEtaleReduction.comultiplication (A := k) (Q (k := k))) ((evaluate (k := k)) p) =
      (cubeEvaluate (k := k)) (sub (X 0) (X 1 + X 2) p) := by
  have he : (TensorAdditiveCocycle.xAdd (AffineEtaleReduction.comultiplication (A := k) (Q (k := k)))).comp ((evaluate (k := k))) =
      ((cubeEvaluate (k := k))).comp (sub (X 0) (X 1 + X 2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.xAdd,evaluate,
      cubeEvaluate,sub,delta_coordinate,Algebra.TensorProduct.one_def,TensorProduct.tmul_add,add_comm]
  exact AlgHom.congr_fun he p

theorem xy_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.xy ((evaluate (k := k)) p) =
      (cubeEvaluate (k := k)) (sub (X 0) (X 1) p) := by
  have he : TensorAdditiveCocycle.xy.comp ((evaluate (k := k))) =
      ((cubeEvaluate (k := k))).comp (sub (X 0) (X 1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.xy,evaluate,
      cubeEvaluate,sub]
  exact AlgHom.congr_fun he p

theorem defect_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.defect (AffineEtaleReduction.comultiplication (A := k) (Q (k := k))) ((evaluate (k := k)) p) =
      (cubeEvaluate (k := k)) (PolynomialCocycleHalving.defect p) := by
  simp only [TensorAdditiveCocycle.defect,PolynomialCocycleHalving.defect,_root_.map_sub,map_add,
    yz_evaluate,addZ_evaluate,xAdd_evaluate,xy_evaluate]

theorem flip_evaluate (p : PairRing (R := k)) :
    TensorAdditiveCocycle.flip ((evaluate (k := k)) p) =
      (evaluate (k := k)) (swap p) := by
  have he : TensorAdditiveCocycle.flip.comp ((evaluate (k := k))) =
      ((evaluate (k := k))).comp (sub (X 1) (X 0)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.flip,evaluate,sub]
  exact AlgHom.congr_fun he p

theorem left_evaluate (p : PairRing (R := k)) :
    (evaluate (k := k)) (FiniteQuotientCocycleReflection.lineEmbed 1 (leftZero p)) =
      Algebra.TensorProduct.includeRight (TensorAdditiveCocycle.leftUnit (AffineEtaleReduction.counit (A := k) (Q (k := k))) ((evaluate (k := k)) p)) := by
  rw [FiniteQuotientCocycleReflection.left_embed]
  have he : ((evaluate (k := k))).comp (sub 0 (X 1)) =
      Algebra.TensorProduct.includeRight.comp
        ((TensorAdditiveCocycle.leftUnit (AffineEtaleReduction.counit (A := k) (Q (k := k)))).comp ((evaluate (k := k)))) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.leftUnit,evaluate,
      sub,epsilon_coordinate,Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun he p

theorem right_evaluate (p : PairRing (R := k)) :
    (evaluate (k := k)) (FiniteQuotientCocycleReflection.lineEmbed 0 (rightZero p)) =
      (Algebra.TensorProduct.includeLeft : (Q (k := k)) →ₐ[k] (Pair (k := k))) (TensorAdditiveCocycle.rightUnit (AffineEtaleReduction.counit (A := k) (Q (k := k))) ((evaluate (k := k)) p)) := by
  rw [FiniteQuotientCocycleReflection.right_embed]
  have he : ((evaluate (k := k))).comp (sub (X 0) 0) =
      (Algebra.TensorProduct.includeLeft : (Q (k := k)) →ₐ[k] (Pair (k := k))).comp
        ((TensorAdditiveCocycle.rightUnit (AffineEtaleReduction.counit (A := k) (Q (k := k)))).comp ((evaluate (k := k)))) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [TensorAdditiveCocycle.rightUnit,evaluate,
      sub,epsilon_coordinate,Algebra.TensorProduct.productMap_apply_tmul]
  exact AlgHom.congr_fun he p


/-- Every whole tensor has ONE unique whole polynomial,without degree bounds. -/
theorem exists_unique (z : Pair (k := k)) : ∃! p : PairRing (R := k), (evaluate (k := k)) p = z := by
  refine ⟨(inverse (k := k)) z,evaluate_inverse z,?_⟩
  intro p hp
  exact (evaluate_injective (k := k)) (hp.trans (evaluate_inverse z).symm)

theorem normalized (p : PairRing (R := k)) :
    TensorAdditiveCocycle.Normalized (AffineEtaleReduction.comultiplication (A := k) (Q (k := k)))
      (AffineEtaleReduction.counit (A := k) (Q (k := k))) ((evaluate (k := k)) p) ↔
      FiniteQuotientCocycleReflection.PolynomialNormalized p := by
  have hd : TensorAdditiveCocycle.defect (AffineEtaleReduction.comultiplication (A := k) (Q (k := k))) ((evaluate (k := k)) p) = 0 ↔ defect p = 0 := by
    rw [defect_evaluate]
    exact ⟨fun h => (cubeEvaluate_injective (k := k)) (h.trans (map_zero (cubeEvaluate (k := k))).symm),fun h => by rw [h,map_zero]⟩
  have hf : TensorAdditiveCocycle.flip ((evaluate (k := k)) p) = (evaluate (k := k)) p ↔ swap p = p := by
    rw [flip_evaluate]
    exact ⟨fun h => (evaluate_injective (k := k)) h,fun h => congrArg (evaluate (k := k)) h⟩
  have hl : TensorAdditiveCocycle.leftUnit (AffineEtaleReduction.counit (A := k) (Q (k := k))) ((evaluate (k := k)) p) = 0 ↔ leftZero p = 0 := by
    constructor
    · intro h
      have he := left_evaluate p
      rw [h,map_zero] at he
      exact FiniteQuotientCocycleReflection.lineEmbed_injective 1
        (((evaluate_injective (k := k)) (he.trans (map_zero (evaluate (k := k))).symm)).trans
          (map_zero (FiniteQuotientCocycleReflection.lineEmbed 1)).symm)
    · intro h
      have he := left_evaluate p
      rw [h,map_zero,map_zero] at he
      have hh := congrArg (TensorAdditiveCocycle.leftUnit (AffineEtaleReduction.counit (A := k) (Q (k := k)))) he.symm
      simpa [TensorAdditiveCocycle.leftUnit,Algebra.TensorProduct.productMap_apply_tmul] using hh
  have hr : TensorAdditiveCocycle.rightUnit (AffineEtaleReduction.counit (A := k) (Q (k := k))) ((evaluate (k := k)) p) = 0 ↔ rightZero p = 0 := by
    constructor
    · intro h
      have he := right_evaluate p
      rw [h,map_zero] at he
      exact FiniteQuotientCocycleReflection.lineEmbed_injective 0
        (((evaluate_injective (k := k)) (he.trans (map_zero (evaluate (k := k))).symm)).trans
          (map_zero (FiniteQuotientCocycleReflection.lineEmbed 0)).symm)
    · intro h
      have he := right_evaluate p
      rw [h,map_zero,map_zero] at he
      have hh := congrArg (TensorAdditiveCocycle.rightUnit (AffineEtaleReduction.counit (A := k) (Q (k := k)))) he.symm
      simpa [TensorAdditiveCocycle.rightUnit,Algebra.TensorProduct.productMap_apply_tmul] using hh
  exact and_congr hd (and_congr hf (and_congr hl hr))

theorem normalized_inverse (z : Pair (k := k)) :
    TensorAdditiveCocycle.Normalized (AffineEtaleReduction.comultiplication (A := k) (Q (k := k)))
      (AffineEtaleReduction.counit (A := k) (Q (k := k))) z ↔
      FiniteQuotientCocycleReflection.PolynomialNormalized ((inverse (k := k)) z) := by
  simpa only [evaluate_inverse] using normalized ((inverse (k := k)) z)

end LocalDensityMass.GaPolynomialTensorCocycle
