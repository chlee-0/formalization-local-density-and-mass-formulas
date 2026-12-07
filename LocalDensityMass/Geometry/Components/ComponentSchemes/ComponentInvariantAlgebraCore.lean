import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisActionCore

/-! Finite etale invariant algebras for the component action.
Finite-dimensionality follows from scalar independence, without a supplied
finite Galois field, support, model or descent certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.SemilinearFunctions
variable {k K C : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K] [Fintype C]
  (t : (K ≃ₐ[k] K) → C ≃ C)

/-- The invariant algebra, with all coefficients. -/
abbrev invariantAlgebra := equivFixedSubalgebra (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ))

/-- Scalar independence bounds the entire invariant algebra by the finite label set. No continuity or finite-action premise is needed. -/
theorem invariant_finiteDimensional : FiniteDimensional k (invariantAlgebra t) := by
  let b := Module.Free.chooseBasis k (invariantAlgebra t)
  have hi := invariant_linearIndependent t b b.linearIndependent
  letI := hi.finite
  exact Module.Finite.of_basis b

/-- Dimension cannot exceed the number of geometric labels. -/
theorem invariant_finrank_le_card : Module.finrank k (invariantAlgebra t) ≤ Fintype.card C := by
  letI := invariant_finiteDimensional t
  let b := Module.Free.chooseBasis k (invariantAlgebra t)
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex k (invariantAlgebra t))
  have hi := invariant_linearIndependent t b b.linearIndependent
  rw [Module.finrank_eq_card_basis b]
  simpa only [Module.finrank_fintype_fun_eq_card] using hi.fintype_card_le_finrank

/-- Finite etaleness follows from the constructed finite dimension
and reduced function algebra, over the perfect field. -/
theorem invariant_finiteEtale : Module.Finite k (invariantAlgebra t) ∧
    Algebra.Etale k (invariantAlgebra t) := by
  letI := invariant_finiteDimensional t
  letI : IsReduced (invariantAlgebra t) :=
    isReduced_of_injective (invariantAlgebra t).val.toRingHom Subtype.val_injective
  exact ⟨inferInstance,finiteReduced_etale⟩

/-- Scalar-extension coordinate map; surjectivity is a separate step. -/
def invariantScalarMap : K ⊗[k] invariantAlgebra t →ₐ[K] (C → K) :=
  Algebra.TensorProduct.lift (Algebra.ofId K (C → K)) (invariantAlgebra t).val
    (fun _ _ => Commute.all _ _)

omit [PerfectField k] [IsAlgClosed K] [Algebra.IsAlgebraic k K] [Fintype C] in
theorem invariantScalarMap_tmul (a : K) (f : invariantAlgebra t) (c : C) :
    invariantScalarMap t (a ⊗ₜ[k] f) c = a * f.val c := rfl

/-- Entire tensor kernel is zero, using the same invariant basis. -/
theorem invariantScalarMap_injective : Function.Injective (invariantScalarMap t) := by
  classical
  letI := invariant_finiteDimensional t
  let b := Module.Free.chooseBasis k (invariantAlgebra t)
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex k (invariantAlgebra t))
  let bK := b.baseChange K
  have hi := invariant_linearIndependent t b b.linearIndependent
  have hb (i) : invariantScalarMap t (bK i) = (b i).val := by
    funext c
    rw [Module.Basis.baseChange_apply,invariantScalarMap_tmul,one_mul]
  apply (injective_iff_map_eq_zero (invariantScalarMap t)).mpr
  intro x hx
  have h := congrArg (invariantScalarMap t) (bK.sum_repr x)
  rw [map_sum] at h
  simp only [map_smul,hb,hx] at h
  have hc := Fintype.linearIndependent_iff.mp hi (fun i => bK.repr x i) h
  apply bK.repr.injective
  apply Finsupp.ext
  intro i
  exact (hc i).trans (congrArg (fun z => z i) bK.repr.map_zero).symm

/-- Whole reindexing of invariant algebras, retaining every coefficient. -/
def invariantReindex {C' : Type u} (t' : (K ≃ₐ[k] K) → C' ≃ C')
    (e : C' ≃ C) (he : ∀ σ c, e (t' σ c) = t σ (e c)) :
    invariantAlgebra t ≃ₐ[k] invariantAlgebra t' where
  toFun f := ⟨fun c => f.val (e c),by
    intro σ
    funext c
    change σ (f.val (e (t' σ c))) = f.val (e c)
    rw [he]
    exact congrFun (f.property σ) (e c)⟩
  invFun f := ⟨fun c => f.val (e.symm c),by
    intro σ
    funext c
    have hh : e.symm (t σ c) = t' σ (e.symm c) := by
      apply e.injective
      rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]
    change σ (f.val (e.symm (t σ c))) = f.val (e.symm c)
    rw [hh]
    exact congrFun (f.property σ) (e.symm c)⟩
  left_inv f := by apply Subtype.ext; funext c; exact congrArg f.val (e.apply_symm_apply c)
  right_inv f := by apply Subtype.ext; funext c; exact congrArg f.val (e.symm_apply_apply c)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end LocalDensityMass.SemilinearFunctions

namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Base-invariant algebra of same geometric labels. -/
abbrev invariantAlgebra := SemilinearFunctions.invariantAlgebra
  (fun σ : K ≃ₐ[k] K => (componentMulEquiv E σ).toEquiv)

theorem invariantAlgebra_finiteEtale : Module.Finite k (invariantAlgebra (K := K) E) ∧
    Algebra.Etale k (invariantAlgebra (K := K) E) := SemilinearFunctions.invariant_finiteEtale _

/-- Finite-etale scheme candidate over k. Identification with
the represented component quotient still requires scalar recovery and projection. -/
def invariantScheme : Over (NaiveOrthogonal.Base (A := k)) :=
  AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)

theorem invariantScheme_finite : IsFinite (invariantScheme (K := K) E).hom := by
  letI := (invariantAlgebra_finiteEtale (K := K) E).1
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem invariantScheme_smooth : Smooth (invariantScheme (K := K) E).hom := by
  letI := (invariantAlgebra_finiteEtale (K := K) E).2
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

end LocalDensityMass.ComponentGalois
