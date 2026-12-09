import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupFiberNeighborhood
import LocalDensityMass.Geometry.Smoothening.CotangentFaithfulDescent

/-! Faithful field extension eliminates the fibre H1; flatness
and finite presentation then give whole-group smoothness over the base. No fibre/smoothness/H1 certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.GroupSmoothDescent
open AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
attribute [local instance] Over.cartesianMonoidalCategory

/-- The literal tensor swap retains field scalars exactly. -/
def tensorSwap (k : Type u) [Field k] [Algebra A k] :
    letI : Algebra k (R ⊗[A] k) := Algebra.TensorProduct.rightAlgebra
    R ⊗[A] k ≃ₐ[k] k ⊗[A] R := by
  letI : Algebra k (R ⊗[A] k) := Algebra.TensorProduct.rightAlgebra
  exact { __ := Algebra.TensorProduct.comm A R k, commutes' := fun _ => rfl }

/-- Every residue-field tensor group is inherited from the same categorical pullback. -/
def leftTensorGroup (k : Type u) [Field k] [Algebra A k] : GrpObj (affine (A := k) (k ⊗[A] R)) := by
  letI : Algebra k (R ⊗[A] k) := Algebra.TensorProduct.rightAlgebra
  letI := GroupFiberNeighborhood.tensorGroup (A := A) R k
  let e : affine (A := k) (R ⊗[A] k) ≅ affine (A := k) (k ⊗[A] R) :=
    Over.isoMk (Scheme.Spec.mapIso (tensorSwap (A := A) R k).symm.toRingEquiv.toCommRingCatIso.op)
      (specAlgebraEquiv_projection (tensorSwap (A := A) R k))
  exact GrpObj.ofIso e

variable (V : Type u) [CommRing V] [Algebra A V] (ψ : R →ₐ[A] V) (η : V →ₐ[A] A)
variable [Algebra.FinitePresentation A R] [Algebra.Smooth A V] [IsOpenImmersion (affineMap ψ).left]

include η ψ in
/-- Residue-base H1 vanishes for the entire source fibre. -/
theorem fiber_h1 (k : Type u) [Field k] [Algebra A k] :
    Subsingleton (Algebra.H1Cotangent k (k ⊗[A] R)) := by
  let K := AlgebraicClosure k
  letI : Algebra A K := ((algebraMap k K).comp (algebraMap A k)).toAlgebra
  letI : SMul A K := Algebra.toSMul
  letI : SMul k K := Algebra.toSMul
  letI : IsScalarTower A k K := IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := K) (fun _ => rfl)
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  letI := GroupFiberNeighborhood.tensor_smooth (A := A) R K V ψ η
  letI : Algebra.Smooth K (K ⊗[A] R) := Algebra.Smooth.of_equiv (tensorSwap (A := A) R K)
  let e : K ⊗[k] (k ⊗[A] R) ≃ₐ[K] K ⊗[A] R :=
    Algebra.TensorProduct.cancelBaseChange A k K K R
  letI : Algebra.FormallySmooth K (K ⊗[k] (k ⊗[A] R)) := Algebra.FormallySmooth.of_equiv e.symm
  exact CotangentFaithfulDescent.h1_subsingleton (k := k) K

include η ψ in
/-- The field fibre differentials are free by its derived group structure;
faithful H1 descent provides the separate formal-smoothness field. -/
theorem fiber_formallySmooth (k : Type u) [Field k] [Algebra A k] :
    Algebra.FormallySmooth k (k ⊗[A] R) := by
  letI := leftTensorGroup (A := A) R k
  letI := affineGroupKaehler_free (k := k) (k ⊗[A] R)
  letI := fiber_h1 (A := A) R V ψ η k
  exact ⟨inferInstance, inferInstance⟩

include η ψ in
/-- Flat finite-presentation group plus its smooth identity open
is Smooth over the base-A, with all fibre hypotheses derived. -/
theorem group_smooth [Module.Flat A R] : Algebra.Smooth A R := by
  apply Algebra.Smooth.of_formallySmooth_fiber
  intro I hI
  exact fiber_formallySmooth (A := A) R V ψ η I.ResidueField

end LocalDensityMass.GroupSmoothDescent
