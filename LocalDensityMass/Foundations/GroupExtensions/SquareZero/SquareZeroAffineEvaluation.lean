import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroSchemeLift
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic

/-! Affine evaluation of a lift and its reduction on universal pairs and triples. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B C : Type*} [CommRing A]
  [CommRing R] [HopfAlgebra A R] [CommRing B] [HopfAlgebra A B]
  [CommRing C] [Algebra A C] (J : Ideal A)

/-- Pullbacks of the three projections on the right-associated tensor cube. -/
def tripleFirst : Points A B (B ⊗[A] (B ⊗[A] B)) := toConv Algebra.TensorProduct.includeLeft

def tripleSecond : Points A B (B ⊗[A] (B ⊗[A] B)) :=
  toConv (Algebra.TensorProduct.includeRight.comp (first (A := A) (B := B)).ofConv)

def tripleThird : Points A B (B ⊗[A] (B ⊗[A] B)) :=
  toConv (Algebra.TensorProduct.includeRight.comp (second (A := A) (B := B)).ofConv)

@[simp] theorem pair_comp_first (h k : Points A B C) :
    (pair h k).comp (first (A := A) (B := B)).ofConv = h.ofConv :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

@[simp] theorem pair_comp_second (h k : Points A B C) :
    (pair h k).comp (second (A := A) (B := B)).ofConv = k.ofConv :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

/-- Reduction of a `B`-point, with its domain and scalars both base changed. -/
def reduceFibrePoint : Points A B C →* Points (A ⧸ J) (Fibre J B) (Fibre J C) :=
  (TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := A ⧸ J) (A := B)
    (R := Fibre J C)).toMonoidHom.comp (AlgHom.mapValue (reduceAlg J))

@[simp] theorem reducePoint_apply (h : Points A B C) (b : B) :
    (reduceFibrePoint J h).ofConv (reduceAlg J b) = reduceAlg J (h.ofConv b) := by
  change (TauCeti.AlgHom.baseChangePointsMulEquiv
    (AlgHom.mapValue (reduceAlg J) h)).ofConv (1 ⊗ₜ[A] b) = _
  rw [TauCeti.AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul, AlgHom.mapValue_apply, AlgHom.comp_apply]

/-- The prescribed reduction on affine test points is a group homomorphism. -/
def reducedEval (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) :
    Points A B C →* Points A R (Fibre J C) :=
  (TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := A ⧸ J) (A := R)
    (R := Fibre J C)).symm.toMonoidHom.comp
    ((BialgHom.mapDomain (A := Fibre J C) f₀).comp (reduceFibrePoint J))

/-- The scheme reduction condition can be used on every affine test. -/
theorem reduce_eval (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) (f : Points A R B)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀)) (h : Points A B C) :
    AlgHom.mapValue (reduceAlg J) (eval f h) = reducedEval J f₀ h := by
  apply ofConv_injective
  ext r
  have hfr : reduceAlg J (f.ofConv r) = f₀ (reduceAlg J r) :=
    congrArg (fun p : Points A R (Fibre J B) => p.ofConv r) hf
  change reduceAlg J (h.ofConv (f.ofConv r)) = _
  change _ = ((TauCeti.AlgHom.baseChangePointsMulEquiv
    (k := A) (K := A ⧸ J) (A := R) (R := Fibre J C)).symm
      (BialgHom.mapDomain f₀ (reduceFibrePoint J h))).ofConv r
  rw [TauCeti.AlgHom.baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply]
  change reduceAlg J (h.ofConv (f.ofConv r)) = (reduceFibrePoint J h).ofConv (f₀ (reduceAlg J r))
  rw [← hfr, reducePoint_apply]

/-- Evaluate a degree-two point at a pair of points. -/
def evalPair (c : Points A R (B ⊗[A] B)) (h k : Points A B C) : Points A R C :=
  AlgHom.mapValue (pair h k) c

/-- Evaluation commutes with each of the universal-pair pullbacks. -/
theorem evalPair_eval_first (f : Points A R B) (h k : Points A B C) :
    evalPair (eval f first) h k = eval f h := by
  apply ofConv_injective
  change (pair h k).comp ((first (A := A) (B := B)).ofConv.comp f.ofConv) =
    h.ofConv.comp f.ofConv
  rw [← AlgHom.comp_assoc, pair_comp_first]

theorem evalPair_eval_second (f : Points A R B) (h k : Points A B C) :
    evalPair (eval f second) h k = eval f k := by
  apply ofConv_injective
  change (pair h k).comp ((second (A := A) (B := B)).ofConv.comp f.ofConv) =
    k.ofConv.comp f.ofConv
  rw [← AlgHom.comp_assoc, pair_comp_second]

theorem evalPair_eval_product (f : Points A R B) (h k : Points A B C) :
    evalPair (eval f (first (A := A) * second)) h k = eval f (h * k) := by
  have hm := (AlgHom.mapValue (H := B) (pair h k)).map_mul first second
  have hfirst : AlgHom.mapValue (pair h k) first = h := ofConv_injective (pair_comp_first h k)
  have hsecond : AlgHom.mapValue (pair h k) second = k := ofConv_injective (pair_comp_second h k)
  rw [hfirst, hsecond] at hm
  apply ofConv_injective
  change (pair h k).comp ((first * second : Points A B (B ⊗[A] B)).ofConv.comp f.ofConv) =
    (h * k).ofConv.comp f.ofConv
  rw [← AlgHom.comp_assoc]
  exact congrArg (fun p : Points A B C => p.ofConv.comp f.ofConv) hm

end
end LocalDensityMass.Foundations.ConradB35
