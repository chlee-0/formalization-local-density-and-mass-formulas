import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.StageMaps
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitConjugation

/-! Conjugation in (B.3.1) is natural under scalar extension. -/

noncomputable section

open WithConv CategoryTheory
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A R B S T : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]

/-- Conjugation of an affine point by a scalar point. -/
def conjugatePoint {C : Type u} [CommRing C] [Algebra A C] [Algebra S C] [IsScalarTower A S C]
    (g : WithConv (R →ₐ[A] S)) (f : WithConv (R →ₐ[A] C)) :
    WithConv (R →ₐ[A] C) :=
  let c := AlgHom.mapValue (IsScalarTower.toAlgHom A S C) g
  c * f * c⁻¹

theorem conjugatePoint_one {C : Type u} [CommRing C] [Algebra A C] [Algebra S C]
    [IsScalarTower A S C] (f : WithConv (R →ₐ[A] C)) :
    conjugatePoint (1 : WithConv (R →ₐ[A] S)) f = f := by
  simp only [conjugatePoint, map_one, one_mul, inv_one, mul_one]

theorem conjugatePoint_mul {C : Type u} [CommRing C] [Algebra A C] [Algebra S C]
    [IsScalarTower A S C] (g h : WithConv (R →ₐ[A] S)) (f : WithConv (R →ₐ[A] C)) :
    conjugatePoint (g * h) f = conjugatePoint g (conjugatePoint h f) := by
  simp only [conjugatePoint, map_mul, mul_inv_rev, mul_assoc]

theorem mapValue_conjugatePoint
    {C D : Type u} [CommRing C] [CommRing D] [Algebra A C] [Algebra A D]
    [Algebra S C] [Algebra T D] [IsScalarTower A S C] [IsScalarTower A T D]
    (φ : S →ₐ[A] T) (ψ : C →ₐ[A] D)
    (hψ : ψ.comp (IsScalarTower.toAlgHom A S C) = (IsScalarTower.toAlgHom A T D).comp φ)
    (g : WithConv (R →ₐ[A] S)) (f : WithConv (R →ₐ[A] C)) :
    AlgHom.mapValue ψ (conjugatePoint g f) =
      conjugatePoint (AlgHom.mapValue φ g) (AlgHom.mapValue ψ f) := by
  have h : AlgHom.mapValue ψ (AlgHom.mapValue (IsScalarTower.toAlgHom A S C) g) =
      AlgHom.mapValue (IsScalarTower.toAlgHom A T D) (AlgHom.mapValue φ g) := by
    rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, hψ,
      AlgHom.mapValue_comp, MonoidHom.comp_apply]
  simp only [conjugatePoint, map_mul, map_inv, h]

/-- Conjugation on the coordinate homomorphism itself. -/
def conjugateHopf (g : WithConv (R →ₐ[A] A)) (f : R →ₐc[A] B) : R →ₐc[A] B :=
  f.comp (CommHopfAlgCat.innerConjugationIso (CommHopfAlgCat.of A R) g).hom.hom

theorem conjugateHopf_toAlgHom (g : WithConv (R →ₐ[A] A)) (f : R →ₐc[A] B) :
    toConv (conjugateHopf g f).toAlgHom = conjugatePoint g (toConv f.toAlgHom) := by
  let H := CommHopfAlgCat.of A R
  let C := CommAlgCat.of A B
  let F : TauCeti.HopfAlgebra.points (H := H) C := toConv f.toAlgHom
  have h := TauCeti.HopfAlgebra.innerConjugationPointNatIso_hom_app_apply H g C F
  rw [← CommHopfAlgCat.mapPointsFunctor_innerConjugationIso_hom] at h
  apply ofConv_injective
  have hh := congrArg (fun p : TauCeti.HopfAlgebra.points (H := H) C => p.ofConv) h
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hh
  exact hh

def conjugateScalarHom (g : WithConv (R →ₐ[A] S)) (f : ScalarHopfHom A R B S) :
    ScalarHopfHom A R B S :=
  conjugateHopf (TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S)
    (A := R) (R := S) g) f

theorem restrictScalarHom_conjugateScalarHom
    (g : WithConv (R →ₐ[A] S)) (f : ScalarHopfHom A R B S) :
    toConv (restrictScalarHom (conjugateScalarHom g f)) =
      conjugatePoint g (toConv (restrictScalarHom f)) := by
  let e := TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S) (A := R) (R := S)
  let E := TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S) (A := R) (R := S ⊗[A] B)
  have h := congrArg E.symm (conjugateHopf_toAlgHom (e g) f)
  simp only [conjugatePoint, map_mul, map_inv] at h
  rw [AlgHom.baseChangePointsMulEquiv_symm_mapValue, e.symm_apply_apply] at h
  exact h

theorem changeScalarHom_conjugateScalarHom (φ : S →ₐ[A] T)
    (g : WithConv (R →ₐ[A] S)) (f : ScalarHopfHom A R B S) :
    changeScalarHom φ (conjugateScalarHom g f) =
      conjugateScalarHom (AlgHom.mapValue φ g) (changeScalarHom φ f) := by
  apply restrictScalarHom_injective
  apply toConv_injective
  simp only [restrictScalarHom_conjugateScalarHom, restrictScalarHom_changeScalarHom]
  change AlgHom.mapValue (Algebra.TensorProduct.map φ (AlgHom.id A B))
    (toConv (restrictScalarHom (conjugateScalarHom g f))) = _
  rw [restrictScalarHom_conjugateScalarHom, mapValue_conjugatePoint φ]
  · rfl
  · apply AlgHom.ext
    intro s
    change Algebra.TensorProduct.map φ (AlgHom.id A B) (s ⊗ₜ[A] 1) = φ s ⊗ₜ[A] 1
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

theorem scalarHom_conjugateHopf (g : WithConv (R →ₐ[A] A)) (f : R →ₐc[A] B) :
    scalarHom (S := S) (conjugateHopf g f) =
      conjugateScalarHom (AlgHom.mapValue (Algebra.ofId A S) g) (scalarHom f) := by
  apply restrictScalarHom_injective
  apply toConv_injective
  simp only [restrictScalarHom_conjugateScalarHom, restrictScalarHom_scalarHom]
  let ψ : B →ₐ[A] S ⊗[A] B := Algebra.TensorProduct.includeRight
  change AlgHom.mapValue ψ (toConv (conjugateHopf g f).toAlgHom) = _
  rw [conjugateHopf_toAlgHom, mapValue_conjugatePoint (Algebra.ofId A S)]
  · rfl
  · apply AlgHom.ext
    intro a
    change ψ (algebraMap A B a) =
      algebraMap S (S ⊗[A] B) (algebraMap A S a)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

end LocalDensityMass.Foundations.ConradB35
