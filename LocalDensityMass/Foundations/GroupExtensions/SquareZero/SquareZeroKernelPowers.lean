import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelTensor
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation

/-! The tensor comparisons in degrees zero through three use the universal affine tests. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B C D : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [CommRing C] [Algebra A C] [CommRing D] [Algebra A D]
  (J : Ideal A)

/- The scalar action on a product of special-fibre tests is the tensor-product
action over the quotient ring. -/
local instance fibreProductSemiring : CommSemiring (Fibre J C ⊗[A ⧸ J] Fibre J D) :=
  Algebra.TensorProduct.instCommSemiring (R := A ⧸ J) (A := Fibre J C) (B := Fibre J D)

local instance fibreProductAlgebra : Algebra (A ⧸ J) (Fibre J C ⊗[A ⧸ J] Fibre J D) :=
  Algebra.TensorProduct.instAlgebra (R := A ⧸ J) (A := Fibre J C) (B := Fibre J D)

/- The right-associated cube uses the same quotient scalar action on the square factor. -/
local instance fibreTripleSemiring : CommSemiring
    (Fibre J B ⊗[A ⧸ J] (Fibre J B ⊗[A ⧸ J] Fibre J B)) :=
  Algebra.TensorProduct.instCommSemiring (R := A ⧸ J) (A := Fibre J B)
    (B := Fibre J B ⊗[A ⧸ J] Fibre J B)

local instance fibreTripleAlgebra : Algebra (A ⧸ J)
    (Fibre J B ⊗[A ⧸ J] (Fibre J B ⊗[A ⧸ J] Fibre J B)) :=
  Algebra.TensorProduct.instAlgebra (R := A ⧸ J) (A := Fibre J B)
    (B := Fibre J B ⊗[A ⧸ J] Fibre J B)

/-- Reduction commutes with the product of affine tests. -/
def fibreTensorEquiv : Fibre J (C ⊗[A] D) ≃ₐ[A ⧸ J] Fibre J C ⊗[A ⧸ J] Fibre J D :=
  ((Algebra.TensorProduct.cancelBaseChange A (A ⧸ J) (A ⧸ J) (Fibre J C) D).trans
    (Algebra.TensorProduct.assoc A A (A ⧸ J) (A ⧸ J) C D)).symm

@[simp] theorem fibreTensorEquiv_reduce_tmul (c : C) (d : D) :
    fibreTensorEquiv J (reduceAlg J (c ⊗ₜ[A] d)) =
      reduceAlg J c ⊗ₜ[A ⧸ J] reduceAlg J d := by
  change (Algebra.TensorProduct.cancelBaseChange A (A ⧸ J) (A ⧸ J) (Fibre J C) D).symm
    ((Algebra.TensorProduct.assoc A A (A ⧸ J) (A ⧸ J) C D).symm
      ((1 : A ⧸ J) ⊗ₜ[A] (c ⊗ₜ[A] d))) = _
  rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  simp only [reduceAlg, Algebra.TensorProduct.includeRight_apply]

@[simp] theorem fibreTensorEquiv_symm_reduce_tmul (c : C) (d : D) :
    (fibreTensorEquiv J).symm (reduceAlg J c ⊗ₜ[A ⧸ J] reduceAlg J d) =
      reduceAlg J (c ⊗ₜ[A] d) :=
  (fibreTensorEquiv J).symm_apply_eq.mpr (fibreTensorEquiv_reduce_tmul J c d).symm

/-- The special-fibre tensor cube, with the association of factors. -/
def fibreTripleEquiv : Fibre J (B ⊗[A] (B ⊗[A] B)) ≃ₐ[A ⧸ J]
    Fibre J B ⊗[A ⧸ J] (Fibre J B ⊗[A ⧸ J] Fibre J B) :=
  (fibreTensorEquiv (C := B) (D := B ⊗[A] B) J).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Fibre J B ≃ₐ[A ⧸ J] Fibre J B)
      (fibreTensorEquiv (C := B) (D := B) J))

@[simp] theorem fibreTripleEquiv_reduce_tmul (a b c : B) :
    fibreTripleEquiv J (reduceAlg J (a ⊗ₜ[A] (b ⊗ₜ[A] c))) =
      reduceAlg J a ⊗ₜ[A ⧸ J] (reduceAlg J b ⊗ₜ[A ⧸ J] reduceAlg J c) := by
  simp only [fibreTripleEquiv, AlgEquiv.trans_apply, fibreTensorEquiv_reduce_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom,
    AlgHom.id_apply, AlgEquiv.coe_toAlgHom]

@[simp] theorem fibreTripleEquiv_symm_reduce_tmul (a b c : B) :
    (fibreTripleEquiv (B := B) J).symm
        (reduceAlg J a ⊗ₜ[A ⧸ J] (reduceAlg J b ⊗ₜ[A ⧸ J] reduceAlg J c)) =
      reduceAlg J (a ⊗ₜ[A] (b ⊗ₜ[A] c)) :=
  (fibreTripleEquiv (B := B) J).symm_apply_eq.mpr (fibreTripleEquiv_reduce_tmul J a b c).symm

theorem fibreAlgMap_pair (x y : Points A B C) :
    (fibreAlgMap J (pair x y)).comp (fibreTensorEquiv J).symm.toAlgHom =
      pair (toConv (fibreAlgMap J x.ofConv)) (toConv (fibreAlgMap J y.ofConv)) := by
  apply Algebra.TensorProduct.ext'
  intro b c
  obtain ⟨b, rfl⟩ := reduceAlg_surjective J b
  obtain ⟨c, rfl⟩ := reduceAlg_surjective J c
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom, fibreTensorEquiv_symm_reduce_tmul,
    fibreAlgMap_reduce, pair, Algebra.TensorProduct.lift_tmul, ofConv_toConv, map_mul]

@[simp] theorem reduceFibrePoint_ofConv (g : Points A R C) :
    (reduceFibrePoint J g).ofConv = fibreAlgMap J g.ofConv := by
  apply AlgHom.ext
  intro x
  obtain ⟨r, rfl⟩ := reduceAlg_surjective J x
  rw [reducePoint_apply, fibreAlgMap_reduce]

private theorem map_universalConjugation {K H : Type*} [CommRing K] [CommRing H]
    [HopfAlgebra K H] (q : Points A R (R ⊗[A] R) →* Points K H (H ⊗[K] H))
    (hx : q (first (A := A) (B := R)) = first (A := K) (B := H))
    (hy : q (second (A := A) (B := R)) = second (A := K) (B := H)) :
    q (toConv (TauCeti.HopfAlgebra.conjugationAlgHom (R := A) (H := R))) =
      toConv (TauCeti.HopfAlgebra.conjugationAlgHom (R := K) (H := H)) := by
  simp only [TauCeti.HopfAlgebra.toConv_conjugationAlgHom,
    TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom,
    TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom]
  change q (first (A := A) (B := R) * second (A := A) * (first (A := A) (B := R))⁻¹) =
    first (A := K) (B := H) * second (A := K) * (first (A := K) (B := H))⁻¹
  rw [map_mul, map_mul, map_inv, hx, hy]

section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

private def fibreUniversalTestMap : Points A R (R ⊗[A] R) →*
    Points (A ⧸ J) (Fibre J R) (Fibre J R ⊗[A ⧸ J] Fibre J R) :=
  (AlgHom.mapValue (H := Fibre J R) (fibreTensorEquiv (C := R) (D := R) J).toAlgHom).comp
    (reduceFibrePoint (B := R) (C := R ⊗[A] R) J)

private theorem fibreUniversalTestMap_apply (p : Points A R (R ⊗[A] R)) (r : R) :
    (fibreUniversalTestMap J p).ofConv (reduceAlg J r) =
      fibreTensorEquiv J (reduceAlg J (p.ofConv r)) := by
  simp only [fibreUniversalTestMap, MonoidHom.comp_apply, AlgHom.mapValue_apply,
    AlgHom.comp_apply, reduceFibrePoint_ofConv, fibreAlgMap_reduce, AlgEquiv.coe_toAlgHom]

/-- The scalar reduction of the universal conjugation map is universal conjugation. -/
theorem conjugation_reduceAlg (r : R) :
    fibreTensorEquiv J (reduceAlg J (TauCeti.HopfAlgebra.conjugationAlgHom r)) =
      TauCeti.HopfAlgebra.conjugationAlgHom (reduceAlg J r) := by
  have hx : fibreUniversalTestMap J (first (A := A) (B := R)) =
      first (A := A ⧸ J) (B := Fibre J R) := by
    apply ofConv_injective
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := reduceAlg_surjective J x
    rw [fibreUniversalTestMap_apply]
    change fibreTensorEquiv J (reduceAlg J (x ⊗ₜ[A] (1 : R))) = reduceAlg J x ⊗ₜ[A ⧸ J] 1
    rw [fibreTensorEquiv_reduce_tmul, map_one]
  have hy : fibreUniversalTestMap J (second (A := A) (B := R)) =
      second (A := A ⧸ J) (B := Fibre J R) := by
    apply ofConv_injective
    apply AlgHom.ext
    intro y
    obtain ⟨y, rfl⟩ := reduceAlg_surjective J y
    rw [fibreUniversalTestMap_apply]
    change fibreTensorEquiv J (reduceAlg J ((1 : R) ⊗ₜ[A] y)) = 1 ⊗ₜ[A ⧸ J] reduceAlg J y
    rw [fibreTensorEquiv_reduce_tmul, map_one]
  have he := map_universalConjugation (fibreUniversalTestMap (R := R) J) hx hy
  exact (fibreUniversalTestMap_apply J (toConv (TauCeti.HopfAlgebra.conjugationAlgHom
    (R := A) (H := R))) r).symm.trans
      (congrArg (fun p : Points (A ⧸ J) (Fibre J R) (Fibre J R ⊗[A ⧸ J] Fibre J R) =>
        p.ofConv (reduceAlg J r)) he)

end

variable (hJ : J ^ 2 = ⊥) [Algebra.Smooth A R] [Module.Flat A B]

/-- Infinitesimal constants over the base. -/
def kernelCochainEquiv0 :
    Multiplicative (SquareZeroCoefficient J R) ≃* FibreKernel J R A :=
  (((TensorProduct.rid (A ⧸ J) (SquareZeroCoefficient J R)).symm.trans
    ((Algebra.TensorProduct.rid A (A ⧸ J) (A ⧸ J)).symm.toLinearEquiv.lTensor
      (SquareZeroCoefficient J R))).toAddEquiv.toMultiplicative).trans
        (fibreKernelTensorEquiv J hJ)

/-- The kernel at the universal point. -/
def kernelCochainEquiv1 :
    Multiplicative (SquareZeroCoefficient J R ⊗[A ⧸ J] Fibre J B) ≃* FibreKernel J R B :=
  fibreKernelTensorEquiv J hJ

/-- The kernel at the universal pair. -/
def kernelCochainEquiv2 :
    Multiplicative (SquareZeroCoefficient J R ⊗[A ⧸ J]
      (Fibre J B ⊗[A ⧸ J] Fibre J B)) ≃* FibreKernel J R (B ⊗[A] B) :=
  ((fibreTensorEquiv J).symm.toLinearEquiv.lTensor
    (SquareZeroCoefficient J R)).toAddEquiv.toMultiplicative.trans (fibreKernelTensorEquiv J hJ)

/-- The kernel at the universal triple. -/
def kernelCochainEquiv3 :
    Multiplicative (SquareZeroCoefficient J R ⊗[A ⧸ J]
      (Fibre J B ⊗[A ⧸ J] (Fibre J B ⊗[A ⧸ J] Fibre J B))) ≃*
          FibreKernel J R (B ⊗[A] (B ⊗[A] B)) :=
  ((fibreTripleEquiv J).symm.toLinearEquiv.lTensor
    (SquareZeroCoefficient J R)).toAddEquiv.toMultiplicative.trans (fibreKernelTensorEquiv J hJ)

end
end LocalDensityMass.Foundations.ConradB35
