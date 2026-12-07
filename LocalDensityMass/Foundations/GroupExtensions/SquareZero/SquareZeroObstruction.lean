import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroComparison
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroGroupIdentities

/-! Conrad B.2.5 and B.2.6, the obstruction and its correction.
The obstruction is `c_f(x,y) = f(xy) f(y)⁻¹ f(x)⁻¹` at the universal pair. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B C : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [CommRing C] [Algebra A C]
  {J : Ideal A} {f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B} {f : Points A R B}

/-- The defect value at any pair lies in the whole reduction kernel. -/
theorem defect_mem (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀))
    (x y : Points A B C) : defect (eval f) x y ∈ FibreKernel J R C := by
  change AlgHom.mapValue (reduceAlg J) (defect (eval f) x y) = 1
  simp only [defect, map_mul, map_inv, reduce_eval J f₀ f hf]
  let p : Points A R (Fibre J C) := reducedEval J f₀ x
  let q : Points A R (Fibre J C) := reducedEval J f₀ y
  change p * q * q⁻¹ * p⁻¹ = 1
  exact defect_product_cancel p q

/-- Degree two of the obstruction before changing coordinates to the cobar complex. -/
def defectPoint (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀)) :
    FibreKernel J R (B ⊗[A] B) :=
  ⟨defect (eval f) first second, defect_mem hf first second⟩

theorem evalPair_defectPoint
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀))
    (x y : Points A B C) :
    evalPair (defectPoint hf).val x y = defect (eval f) x y := by
  change AlgHom.mapValue (pair x y) (defect (eval f) first second) = defect (eval f) x y
  simp only [defect, map_mul, map_inv]
  change evalPair (eval f (first * second)) x y * (evalPair (eval f second) x y)⁻¹ *
    (evalPair (eval f first) x y)⁻¹ = _
  rw [evalPair_eval_product, evalPair_eval_second, evalPair_eval_first]

theorem eval_mem_fibreKernel (q : FibreKernel J R B) (x : Points A B C) :
    eval q.val x ∈ FibreKernel J R C := by
  let φ := (Algebra.TensorProduct.map (AlgHom.id A (A ⧸ J)) x.ofConv)
  have hφ : (reduceAlg J).comp x.ofConv = φ.comp (reduceAlg J) := by
    ext b
    simp [φ, reduceAlg]
  change AlgHom.mapValue (reduceAlg J) (AlgHom.mapValue x.ofConv q.val) = 1
  rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, hφ, AlgHom.mapValue_comp,
    MonoidHom.comp_apply, q.property, map_one]

section
variable [Algebra.Smooth A R] (e : KernelCobarComparison J f₀)

/-- A scheme lift gives the Conrad obstruction cochain in degree two. -/
def obstructionCochain
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀)) :
    SquareZeroCoefficient J R ⊗[A ⧸ J] (Fibre J B ⊗[A ⧸ J] Fibre J B) :=
  (e.e2.symm (defectPoint hf)).toAdd

theorem obstructionCochain_isCocycle (hJ : J ^ 2 = ⊥)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀)) :
    squareZeroD2 J f₀ (obstructionCochain e hf) = 0 := by
  let x := tripleFirst (A := A) (B := B)
  let y := tripleSecond (A := A) (B := B)
  let z := tripleThird (A := A) (B := B)
  have he : e.e2 (Multiplicative.ofAdd (obstructionCochain e hf)) = defectPoint hf :=
    e.e2.apply_symm_apply _
  have h := e.d2 f hf (obstructionCochain e hf)
  change _ = (eval f x * evalPair _ y z * (eval f x)⁻¹) * (evalPair _ (x * y) z)⁻¹ *
    evalPair _ x (y * z) * (evalPair _ x y)⁻¹ at h
  rw [he, evalPair_defectPoint, evalPair_defectPoint, evalPair_defectPoint,
    evalPair_defectPoint] at h
  have h1 := cocycle_product_eq_one (defect_associativity (eval f) x y z)
    (fibreKernel_commute J hJ (defect_mem hf x y) (defect_mem hf (x * y) z))
    (fibreKernel_commute J hJ (defect_mem hf x y) (defect_mem hf x (y * z)))
  have hzero :
      e.e3 (Multiplicative.ofAdd (squareZeroD2 J f₀ (obstructionCochain e hf))) =
        e.e3 1 := by
    apply Subtype.ext
    rw [h, h1, map_one]
    rfl
  exact congrArg Multiplicative.toAdd (e.e3.injective hzero)

theorem corrected_defect (hJ : J ^ 2 = ⊥)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀))
    (m : SquareZeroCoefficient J R ⊗[A ⧸ J] Fibre J B)
    (hm : squareZeroD1 J f₀ m = obstructionCochain e hf) :
    defect (eval ((e.e1 (Multiplicative.ofAdd m)).val * f))
      (first (A := A) (B := B)) second = 1 := by
  let x := first (A := A) (B := B)
  let y := second (A := A) (B := B)
  let q := e.e1 (Multiplicative.ofAdd m)
  have he : e.e2 (Multiplicative.ofAdd (obstructionCochain e hf)) = defectPoint hf :=
    e.e2.apply_symm_apply _
  have h := e.d1 f hf m
  change _ = (eval f x * eval q.val y * (eval f x)⁻¹) * (eval q.val (x * y))⁻¹ *
    eval q.val x at h
  rw [hm, he] at h
  change defect (eval f) x y = _ at h
  have ha : eval f x * eval q.val y * (eval f x)⁻¹ ∈ FibreKernel J R (B ⊗[A] B) := by
    change AlgHom.mapValue (reduceAlg J) _ = 1
    have hy := eval_mem_fibreKernel q y
    change AlgHom.mapValue (reduceAlg J) (eval q.val y) = 1 at hy
    rw [map_mul, map_mul, map_inv, hy]
    exact conjugate_one (G := Points A R (Fibre J (B ⊗[A] B)))
      (AlgHom.mapValue (reduceAlg J) (eval f x))
  change defect (fun h => eval (q.val * f) h) x y = 1
  simp only [eval_mul]
  rw [defect_translate]
  exact correction_product_eq_one h
    (fibreKernel_commute J hJ (eval_mem_fibreKernel q (x * y)) ha)
    (fibreKernel_commute J hJ (eval_mem_fibreKernel q x) ha)

theorem unit_of_universal_multiplicativity (g : Points A R B)
    (hg : eval g (first (A := A) * second) = eval g first * eval g second) :
    eval g (1 : Points A B A) = 1 := by
  have h := congrArg (fun q => evalPair q (1 : Points A B A) 1) hg
  change _ = AlgHom.mapValue (pair (1 : Points A B A) 1) (_ * _) at h
  rw [map_mul] at h
  change evalPair (eval g (first * second)) (1 : Points A B A) 1 =
    evalPair (eval g first) (1 : Points A B A) 1 *
      evalPair (eval g second) (1 : Points A B A) 1 at h
  rw [evalPair_eval_product, evalPair_eval_first, evalPair_eval_second] at h
  exact one_of_at_identity (eval g) h

/-- Conrad B.2.6, existence. In the shared cobar convention the hypothesis is
`∀ c, d² c = 0 → ∃ m, d¹ m = c`. The three differentials are the signed coface
sums with first coface from the coaction and last coface given by appending `1`.
The comparison input binds the degree-wise cobar cochains to the scheme-theoretic kernels. -/
theorem squareZeroLift_of_twoCocycle_exact (comparison : KernelCobarComparison J f₀) (hJ : J ^ 2 = ⊥)
    (h2 : ∀ c, squareZeroD2 J f₀ c = 0 →
      ∃ m, squareZeroD1 J f₀ m = c) :
    ∃ g : R →ₐc[A] B, AlgHom.mapValue (reduceAlg J) (toConv g.toAlgHom) =
      toConv (specialMap J f₀) := by
  obtain ⟨f, hf⟩ := exists_schemeLift J hJ f₀
  obtain ⟨m, hm⟩ := h2 _ (obstructionCochain_isCocycle comparison hJ hf)
  let q := comparison.e1 (Multiplicative.ofAdd m)
  let g := q.val * f
  have hmul : eval g (first (A := A) * second) = eval g first * eval g second :=
    multiplicative_of_defect_eq_one _ _ _ (corrected_defect comparison hJ hf m hm)
  refine ⟨bialgHomOfMultiplicative g (unit_of_universal_multiplicativity g hmul) hmul, ?_⟩
  let red : Points A R B →* Points A R (Fibre J B) := AlgHom.mapValue (reduceAlg J)
  have hq : red q.val = 1 := q.property
  change red (q.val * f) = toConv (specialMap J f₀)
  calc
    red (q.val * f) = red q.val * red f := red.map_mul _ _
    _ = (1 : Points A R (Fibre J B)) * red f := congrArg (fun v => v * red f) hq
    _ = red f := one_mul (red f)
    _ = toConv (specialMap J f₀) := hf

end
end
end LocalDensityMass.Foundations.ConradB35
