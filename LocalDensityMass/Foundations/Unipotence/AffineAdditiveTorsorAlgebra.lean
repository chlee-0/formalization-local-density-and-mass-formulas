import LocalDensityMass.Foundations.Unipotence.AdditiveDescentCocycle
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The algebra calculation for trivializing an affine additive torsor. The tensor-square
isomorphism and its cocycle identity give an algebra isomorphism.
See Milne, *Algebraic Groups*, 2.72 and 14.66. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineAdditiveTorsorAlgebra
universe u v
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- Translation of the one-variable polynomial algebra, over arbitrary rings. -/
def translation (s : S) : MvPolynomial Unit S ≃ₐ[S] MvPolynomial Unit S :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun _ : Unit => MvPolynomial.X () + MvPolynomial.C s)
    (MvPolynomial.aeval fun _ : Unit => MvPolynomial.X () - MvPolynomial.C s)
    (by ext i; cases i; simp)
    (by ext i; cases i; simp)

@[simp] theorem translation_X (s : S) :
    translation S s (MvPolynomial.X ()) = MvPolynomial.X () + MvPolynomial.C s := by
  simp [translation]

/-- The evaluation on the right tensor factor. -/
def scalarEvaluation (s : S) :
    S ⊗[R] MvPolynomial Unit R →ₐ[S] S ⊗[R] S :=
  Algebra.TensorProduct.map (AlgHom.id S S) (MvPolynomial.aeval fun _ : Unit => s)

@[simp] theorem scalarEvaluation_tmul (s a : S) (p : MvPolynomial Unit R) :
    scalarEvaluation R S s (a ⊗ₜ[R] p) =
      a ⊗ₜ[R] (MvPolynomial.aeval fun _ : Unit => s) p := rfl

/-- Same coboundary coordinate is polynomial. The tensor equivalence and
whole boundary equation remain explicit in this generic algebra helper. -/
theorem polynomial_coordinate_of_boundary [Module.FaithfullyFlat R S]
    (e : S ⊗[R] S ≃ₐ[S] MvPolynomial Unit S) (s : S)
    (hs : e.symm (MvPolynomial.X ()) = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1) :
    Function.Bijective (MvPolynomial.aeval (R := R) fun _ : Unit => s) := by
  have hleft : e (s ⊗ₜ[R] 1) = MvPolynomial.C s := e.commutes s
  have hright : e (1 ⊗ₜ[R] s) = MvPolynomial.X () + MvPolynomial.C s := by
    have h := congrArg e hs
    rw [e.apply_symm_apply, map_sub, hleft] at h
    exact (sub_eq_iff_eq_add).mp h.symm
  let q := MvPolynomial.algebraTensorAlgEquiv (σ := Unit) R S
  have hmaps : e.toAlgHom.comp ((scalarEvaluation R S s).comp q.symm.toAlgHom) =
      (translation S s).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    change e (scalarEvaluation R S s (q.symm (MvPolynomial.X ()))) =
      translation S s (MvPolynomial.X ())
    rw [show q.symm (MvPolynomial.X ()) = 1 ⊗ₜ[R] MvPolynomial.X () from
      MvPolynomial.algebraTensorAlgEquiv_symm_X R S ()]
    rw [scalarEvaluation_tmul, MvPolynomial.aeval_X, hright, translation_X]
  have hwhole (z : S ⊗[R] MvPolynomial Unit R) :
      scalarEvaluation R S s z = e.symm (translation S s (q z)) := by
    apply e.injective
    have h := congrArg (fun f : MvPolynomial Unit S →ₐ[S] MvPolynomial Unit S => f (q z)) hmaps
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      q.symm_apply_apply, e.apply_symm_apply] using h
  have hbij : Function.Bijective (scalarEvaluation R S s) := by
    have heq : (fun z => scalarEvaluation R S s z) =
        e.symm ∘ translation S s ∘ q := funext hwhole
    change Function.Bijective (fun z => scalarEvaluation R S s z)
    rw [heq]
    exact e.symm.bijective.comp ((translation S s).bijective.comp q.bijective)
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S
    (MvPolynomial.aeval (R := R) fun _ : Unit => s).toLinearMap).mp
  exact hbij

/-- Over a faithfully flat cover S/R, the tensor-square trivialization and the
additive cocycle give a polynomial coordinate over R. -/
theorem polynomial_coordinate [Module.FaithfullyFlat R S]
    (e : S ⊗[R] S ≃ₐ[S] MvPolynomial Unit S)
    (hcocycle : AdditiveDescentCocycle.differential R S (e.symm (MvPolynomial.X ())) = 0) :
    ∃ s : S, Function.Bijective (MvPolynomial.aeval (R := R) fun _ : Unit => s) := by
  obtain ⟨s, hs⟩ := AdditiveDescentCocycle.cocycle_is_coboundary R S
    (e.symm (MvPolynomial.X ())) hcocycle
  exact ⟨s, polynomial_coordinate_of_boundary R S e s hs⟩

/-- The resulting affine-line algebra isomorphism is over the base. -/
theorem exists_polynomial_algEquiv [Module.FaithfullyFlat R S]
    (e : S ⊗[R] S ≃ₐ[S] MvPolynomial Unit S)
    (hcocycle : AdditiveDescentCocycle.differential R S (e.symm (MvPolynomial.X ())) = 0) :
    Nonempty (MvPolynomial Unit R ≃ₐ[R] S) := by
  obtain ⟨s, hs⟩ := polynomial_coordinate R S e hcocycle
  exact ⟨AlgEquiv.ofBijective (MvPolynomial.aeval fun _ : Unit => s) hs⟩

end LocalDensityMass.AffineAdditiveTorsorAlgebra
