import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroComparison
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroGroupIdentities

/-! Conrad B.2.6, conjugacy of two homomorphism lifts by a kernel point. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [Algebra.Smooth A R]
  {J : Ideal A} {f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B}
  (e : KernelCobarComparison J f₀)

/-- The left quotient of the lifts is an infinitesimal point on the domain. -/
def differencePoint (f g : R →ₐc[A] B)
    (hf : AlgHom.mapValue (reduceAlg J) (toConv f.toAlgHom) = toConv (specialMap J f₀))
    (hg : AlgHom.mapValue (reduceAlg J) (toConv g.toAlgHom) = toConv (specialMap J f₀)) :
    FibreKernel J R B :=
  ⟨toConv g.toAlgHom * (toConv f.toAlgHom)⁻¹, by
    change AlgHom.mapValue (reduceAlg J) (_ * _⁻¹) = 1
    rw [map_mul, map_inv, hg, hf, mul_inv_cancel]⟩

/-- The difference of two homomorphism lifts is a degree-one cobar cocycle. -/
theorem differencePoint_isCocycle (f g : R →ₐc[A] B)
    (hf : AlgHom.mapValue (reduceAlg J) (toConv f.toAlgHom) = toConv (specialMap J f₀))
    (hg : AlgHom.mapValue (reduceAlg J) (toConv g.toAlgHom) = toConv (specialMap J f₀)) :
    squareZeroD1 J f₀ (e.e1.symm (differencePoint f g hf hg)).toAdd = 0 := by
  let x := first (A := A) (B := B)
  let y := second (A := A) (B := B)
  let F : Points A R B := toConv f.toAlgHom
  let q := differencePoint f g hf hg
  let m := (e.e1.symm q).toAdd
  have he : e.e1 (Multiplicative.ofAdd m) = q := e.e1.apply_symm_apply _
  have h := e.d1 F hf m
  change _ = (eval F x * eval (e.e1 (Multiplicative.ofAdd m)).val y * (eval F x)⁻¹) *
    (eval (e.e1 (Multiplicative.ofAdd m)).val (x * y))⁻¹ *
    eval (e.e1 (Multiplicative.ofAdd m)).val x at h
  rw [he] at h
  have hdiff : eval q.val (x * y) =
      eval q.val x * (eval F x * eval q.val y * (eval F x)⁻¹) := by
    simp only [q, differencePoint, eval_mul, eval_inv, F]
    exact difference_mul _ _ (eval_bialgHom_mul f) (eval_bialgHom_mul g) x y
  rw [hdiff] at h
  have hz : (e.e2 (Multiplicative.ofAdd (squareZeroD1 J f₀ m))).val = 1 :=
    h.trans (by group)
  have hm : e.e2 (Multiplicative.ofAdd (squareZeroD1 J f₀ m)) = e.e2 1 := by
    apply Subtype.ext
    rw [map_one]
    exact hz
  exact congrArg Multiplicative.toAdd (e.e2.injective hm)

theorem constantPoint_mem {m : Points A R A} (hm : m ∈ FibreKernel J R A) :
    constantPoint (C := B) m ∈ FibreKernel J R B := by
  change AlgHom.mapValue (reduceAlg J) (AlgHom.mapValue (Algebra.ofId A B) m) = 1
  change AlgHom.mapValue (reduceAlg J) m = 1 at hm
  have hφ : (reduceAlg (C := B) J).comp (Algebra.ofId A B) =
      (Algebra.TensorProduct.map (AlgHom.id A (A ⧸ J)) (Algebra.ofId A B)).comp
        (reduceAlg (C := A) J) := by
    ext a <;> simp [reduceAlg]
  rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, hφ, AlgHom.mapValue_comp,
    MonoidHom.comp_apply, hm, map_one]

/-- Conrad B.2.6, conjugacy. The hypothesis is
`∀ m, d¹ m = 0 → ∃ t, d⁰ t = m`, in the shared right cobar convention
`d⁰ t = ρ(t) - t ⊗ 1` and `d¹(t ⊗ b) = ρ(t) ⊗ b - t ⊗ Δ(b) + t ⊗ b ⊗ 1`.
Thus the conjugator is the inverse of the constant kernel point encoding `t`. -/
theorem squareZeroConjugate_of_cocycle_exact (comparison : KernelCobarComparison J f₀)
    (hJ : J ^ 2 = ⊥)
    (h1 : ∀ m, squareZeroD1 J f₀ m = 0 →
      ∃ t, squareZeroD0 J f₀ t = m)
    (f g : R →ₐc[A] B)
    (hf : AlgHom.mapValue (reduceAlg J) (toConv f.toAlgHom) = toConv (specialMap J f₀))
    (hg : AlgHom.mapValue (reduceAlg J) (toConv g.toAlgHom) = toConv (specialMap J f₀)) :
    ∃ s : FibreKernel J R A, toConv g.toAlgHom =
      constantPoint s.val * toConv f.toAlgHom * (constantPoint s.val)⁻¹ := by
  let F : Points A R B := toConv f.toAlgHom
  let G : Points A R B := toConv g.toAlgHom
  obtain ⟨t, ht⟩ := h1 _ (differencePoint_isCocycle comparison f g hf hg)
  let T := comparison.e0 (Multiplicative.ofAdd t)
  let p : Points A R B := constantPoint T.val
  have h := comparison.d0 F hf t
  change _ = (F * p * F⁻¹) * p⁻¹ at h
  have he : comparison.e1
      (Multiplicative.ofAdd (comparison.e1.symm (differencePoint f g hf hg)).toAdd) =
      differencePoint f g hf hg := comparison.e1.apply_symm_apply _
  rw [ht, he] at h
  change G * F⁻¹ = (F * p * F⁻¹) * p⁻¹ at h
  have hp : p ∈ FibreKernel J R B := constantPoint_mem T.property
  have hconj : F * p * F⁻¹ ∈ FibreKernel J R B := by
    change AlgHom.mapValue (reduceAlg J) _ = 1
    have hp' : AlgHom.mapValue (reduceAlg J) p = 1 := hp
    rw [map_mul, map_mul, map_inv, hp']
    exact conjugate_one (G := Points A R (Fibre J B)) (AlgHom.mapValue (reduceAlg J) F)
  have hflip : G * F⁻¹ = p⁻¹ * (F * p * F⁻¹) :=
    h.trans (fibreKernel_commute J hJ hconj (Subgroup.inv_mem _ hp)).eq
  refine ⟨T⁻¹, ?_⟩
  let const : Points A R A →* Points A R B := AlgHom.mapValue (Algebra.ofId A B)
  have hinv : const (T.val⁻¹) = p⁻¹ := const.map_inv T.val
  change G = const (T.val⁻¹) * F * (const (T.val⁻¹))⁻¹
  rw [hinv]
  exact conjugate_of_leftQuotient (G := Points A R B) hflip

end
end LocalDensityMass.Foundations.ConradB35
