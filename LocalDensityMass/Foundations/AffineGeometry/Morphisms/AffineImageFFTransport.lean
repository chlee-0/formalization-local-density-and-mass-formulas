import LocalDensityMass.Geometry.Kernel.Unipotence.AffineNilpotentKernelMap

/-! Faithful flatness through the same mixed/self tensor maps.
Whole kernels and the coordinate triangles are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.FaithfullyFlatTensorMap
universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Scalar tensor of a faithfully flat algebra homomorphism.
The comparison is Mathlib's pushout cancellation equivalence. -/
theorem lTensor {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : B →ₐ[k] C)
    (hf : f.toRingHom.FaithfullyFlat) :
    (Algebra.TensorProduct.map (AlgHom.id k A) f).toRingHom.FaithfullyFlat := by
  algebraize [f.toRingHom, (Algebra.TensorProduct.lTensor (S := A) A f).toRingHom]
  let e : A ⊗[k] C ≃ₐ[A ⊗[k] B] (A ⊗[k] B) ⊗[B] C :=
    { __ := (Algebra.IsPushout.cancelBaseChangeAlg _ _ _ _ _).symm,
      commutes' x := congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor k B C A) x) }
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e.toLinearEquiv

/-- Transport through both entire maps, without a supplied FF comparison. -/
theorem of_equivalences {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D) (e : A ≃+* C) (q : B ≃+* D)
    (h : q.toRingHom.comp f = g.comp e.toRingHom) (hg : g.FaithfullyFlat) :
    f.FaithfullyFlat := by
  have he : (g.comp e.toRingHom).FaithfullyFlat :=
    RingHom.FaithfullyFlat.stableUnderComposition e.toRingHom g
      (RingHom.FaithfullyFlat.of_bijective e.bijective) hg
  have hq : (q.symm.toRingHom.comp (g.comp e.toRingHom)).FaithfullyFlat :=
    RingHom.FaithfullyFlat.stableUnderComposition (g.comp e.toRingHom) q.symm.toRingHom he
      (RingHom.FaithfullyFlat.of_bijective q.symm.bijective)
  have hh : q.symm.toRingHom.comp (g.comp e.toRingHom) = f := by
    rw [← h]
    ext x
    exact q.symm_apply_apply (f x)
  rwa [hh] at hq
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Faithful-flat descent for the coefficient tensor map.
All scalar structures are the ones induced by f and includeRight. -/
theorem of_lTensor {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Module.FaithfullyFlat k A]
    (f : B →ₐ[k] C)
    (hf : (Algebra.TensorProduct.map (AlgHom.id k A) f).toRingHom.FaithfullyFlat) :
    f.toRingHom.FaithfullyFlat := by
  have hcover : (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.isStableUnderBaseChange k A B (A ⊗[k] B)
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hcomp := RingHom.FaithfullyFlat.stableUnderComposition
    (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom
    (Algebra.TensorProduct.map (AlgHom.id k A) f).toRingHom hcover hf
  have htriangle : (Algebra.TensorProduct.map (AlgHom.id k A) f).toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom =
      (Algebra.TensorProduct.includeRight : C →ₐ[k] A ⊗[k] C).toRingHom.comp f.toRingHom := by
    ext b
    simp
  rw [htriangle] at hcomp
  have hsurj : Function.Surjective (PrimeSpectrum.comap f.toRingHom) := by
    intro p
    obtain ⟨q,hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hcomp).2 p
    refine ⟨PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : C →ₐ[k] A ⊗[k] C).toRingHom q,?_⟩
    simpa only [← PrimeSpectrum.comap_comp_apply] using hq
  have hnative : (Algebra.TensorProduct.lTensor (S := A) A f).toRingHom.FaithfullyFlat := hf
  algebraize [f.toRingHom, (Algebra.TensorProduct.lTensor (S := A) A f).toRingHom]
  letI : Module.FaithfullyFlat (A ⊗[k] B) (A ⊗[k] C) := hnative
  letI : Module.FaithfullyFlat B (A ⊗[k] B) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hcover
  let e : A ⊗[k] C ≃ₐ[A ⊗[k] B] (A ⊗[k] B) ⊗[B] C :=
    { __ := (Algebra.IsPushout.cancelBaseChangeAlg _ _ _ _ _).symm,
      commutes' x := congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor k B C A) x) }
  letI : Module.Flat (A ⊗[k] B) ((A ⊗[k] B) ⊗[B] C) :=
    Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  letI : Module.Flat B C := Module.Flat.of_flat_tensorProduct B C (A ⊗[k] B)
  exact RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨by
    change Module.Flat B C
    infer_instance,hsurj⟩
end LocalDensityMass.FaithfullyFlatTensorMap

namespace LocalDensityMass.AffineImageFFTransport
open AffineEtaleReduction AffineKernelPairTensor AffineMixedKernelMaps
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (D B R : Type u) [CommRing D] [CommRing B] [CommRing R]
  [Algebra k D] [Algebra k B] [Algebra k R] [Algebra D B] [algebraDR : Algebra D R] [Algebra B R]
  [IsScalarTower k D B] [towerkDR : IsScalarTower k D R] [IsScalarTower k B R] [towerDBR : IsScalarTower D B R]
  [GrpObj (affine (A := k) D)] [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)] [IsMonHom (projection (k := k) D B)]
  [IsMonHom (projection (k := k) D R)]

theorem kernelTensor_faithfullyFlat
    (h : (kernelCoordinates (k := k) D B R).toRingHom.FaithfullyFlat) :
    (kernelTensorMap (k := k) D B R).toRingHom.FaithfullyFlat :=
  FaithfullyFlatTensorMap.lTensor (A := R) (kernelCoordinates (k := k) D B R) h

/-- Same alpha=id_R tensor_D(B->R),through the entire coordinate triangle. -/
theorem coefficient_faithfullyFlat
    (h : (kernelCoordinates (k := k) D B R).toRingHom.FaithfullyFlat) :
    (coefficientMap D B R).toRingHom.FaithfullyFlat := by
  exact FaithfullyFlatTensorMap.of_equivalences
    (coefficientMap D B R).toRingHom (kernelTensorMap (k := k) D B R).toRingHom
    (AffineMixedKernelTensor.tensorEquiv (k := k) D B R).toRingEquiv
    (AffineKernelPairTensor.tensorEquiv (k := k) D R).toRingEquiv
    (tensorMap_triangle (k := k) D B R) (kernelTensor_faithfullyFlat (k := k) D B R h)

/-- Explicit generic nilpotent CASE. Primitive producers derive all inputs. -/
theorem coefficient_of_nilpotent [Module.Flat D R] (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn :
      letI := AffineNilpotentKernelMap.targetCoordinateGroup (k := k) D B
      AffineKernelCoordinates.augmentation (k := k) (KernelRing (k := k) D B) ^ n = ⊥) :
    (coefficientMap D B R).toRingHom.FaithfullyFlat := by
  exact coefficient_faithfullyFlat (k := k) D B R
    (AffineNilpotentKernelMap.coordinate_faithfullyFlat (k := k) D B R hi hn)

/-- The tensor projection has both scheme properties. -/
theorem coefficient_flat_surjective
    (h : (kernelCoordinates (k := k) D B R).toRingHom.FaithfullyFlat) :
    Flat (Spec.map (CommRingCat.ofHom (coefficientMap D B R).toRingHom)) ∧
    Surjective (Spec.map (CommRingCat.ofHom (coefficientMap D B R).toRingHom)) :=
  (flat_and_surjective_SpecMap_iff _).mpr (coefficient_faithfullyFlat (k := k) D B R h)
/-- Descent along D->R for same B->R. -/
theorem projection_faithfullyFlat [Module.FaithfullyFlat D R]
    (h : (kernelCoordinates (k := k) D B R).toRingHom.FaithfullyFlat) :
    (algebraMap B R).FaithfullyFlat := by
  exact FaithfullyFlatTensorMap.of_lTensor (A := R) (IsScalarTower.toAlgHom D B R)
    (coefficient_faithfullyFlat (k := k) D B R h)
end LocalDensityMass.AffineImageFFTransport
