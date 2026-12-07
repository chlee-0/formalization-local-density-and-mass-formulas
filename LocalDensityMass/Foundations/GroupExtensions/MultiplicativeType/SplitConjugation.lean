import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitCoordinates
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation

/-! Conjugate in the represented point group, with the conjugating point
extended along the coefficient unit. TauCeti's inner automorphism supplies
the Hopf morphism and its point formula on the same group. -/

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A R M S T : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommGroup M] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]

private def coefficientUnit (A S M : Type u) [CommRing A] [CommRing S] [Algebra A S]
    [CommGroup M] : S →ₐ[A] MonoidAlgebra S M :=
  (Algebra.ofId S (MonoidAlgebra S M)).restrictScalars A

/-- Conjugation on the (S[M])-valued point of (G) associated to a morphism
from (D_S(M)). The formula is (g_S * f * g_S⁻¹) in convolution. -/
def conjugateCoordinates (g : WithConv (R →ₐ[A] S)) (f : R →ₐ[A] MonoidAlgebra S M) :
    WithConv (R →ₐ[A] MonoidAlgebra S M) :=
  let c := AlgHom.mapValue (coefficientUnit A S M) g
  c * toConv f * c⁻¹

@[simp]
theorem conjugateCoordinates_one (f : R →ₐ[A] MonoidAlgebra S M) :
    conjugateCoordinates 1 f = toConv f := by
  simp only [conjugateCoordinates, map_one, one_mul, inv_one, mul_one]

theorem conjugateCoordinates_mul (g h : WithConv (R →ₐ[A] S))
    (f : R →ₐ[A] MonoidAlgebra S M) :
    conjugateCoordinates (g * h) f =
      conjugateCoordinates g (conjugateCoordinates h f).ofConv := by
  simp only [conjugateCoordinates, map_mul, mul_inv_rev, toConv_ofConv, mul_assoc]

theorem mapValue_conjugateCoordinates (φ : S →ₐ[A] T) (g : WithConv (R →ₐ[A] S))
    (f : R →ₐ[A] MonoidAlgebra S M) :
    AlgHom.mapValue (MonoidAlgebra.mapAlgHom M φ) (conjugateCoordinates g f) =
      conjugateCoordinates (AlgHom.mapValue φ g) ((MonoidAlgebra.mapAlgHom M φ).comp f) := by
  have h : (MonoidAlgebra.mapAlgHom M φ).comp (coefficientUnit A S M) =
      (coefficientUnit A T M).comp φ := by
    apply AlgHom.ext
    intro s
    change MonoidAlgebra.mapAlgHom M φ (MonoidAlgebra.single 1 s) =
      MonoidAlgebra.single 1 (φ s)
    exact MonoidAlgebra.mapAlgHom_single φ 1 s
  have hconst : AlgHom.mapValue (MonoidAlgebra.mapAlgHom M φ)
      (AlgHom.mapValue (coefficientUnit A S M) g) =
      AlgHom.mapValue (coefficientUnit A T M) (AlgHom.mapValue φ g) := by
    rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, h,
      AlgHom.mapValue_comp, MonoidHom.comp_apply]
  simp only [conjugateCoordinates, map_mul, map_inv, hconst] <;> rfl

/-- Conjugation of a scalar-extended group homomorphism, using the representing
Hopf-algebra automorphism from TauCeti. -/
def conjugateSplit (g : WithConv (R →ₐ[A] S)) (f : SplitHom A R M S) :
    SplitHom A R M S :=
  let H := CommHopfAlgCat.of S (S ⊗[A] R)
  f.comp (CommHopfAlgCat.innerConjugationIso H
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S) (A := R) (R := S) g)).hom.hom

theorem restrictSplit_conjugateSplit (g : WithConv (R →ₐ[A] S)) (f : SplitHom A R M S) :
    toConv (restrictSplit (conjugateSplit g f)) = conjugateCoordinates g (restrictSplit f) := by
  let H := CommHopfAlgCat.of S (S ⊗[A] R)
  let C := CommAlgCat.of S (MonoidAlgebra S M)
  let e := TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S) (A := R) (R := S)
  let q : TauCeti.HopfAlgebra.points (H := H) (CommAlgCat.of S S) := e g
  let F : TauCeti.HopfAlgebra.points (H := H) C := toConv f.toAlgHom
  have h := TauCeti.HopfAlgebra.innerConjugationPointNatIso_hom_app_apply H q C F
  rw [← CommHopfAlgCat.mapPointsFunctor_innerConjugationIso_hom] at h
  have hh : toConv (conjugateSplit g f).toAlgHom =
      TauCeti.HopfAlgebra.extendPoint H C q * F * (TauCeti.HopfAlgebra.extendPoint H C q)⁻¹ := by
    apply WithConv.ofConv_injective
    have hr := congrArg (fun p : TauCeti.HopfAlgebra.points (H := H) C => p.ofConv) h
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hr
    exact hr
  let E := TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S) (A := R)
    (R := MonoidAlgebra S M)
  have hc := congrArg E.symm hh
  simp only [map_mul, map_inv] at hc
  have he : E.symm (TauCeti.HopfAlgebra.extendPoint H C q) =
      AlgHom.mapValue (coefficientUnit A S M) g := by
    change (TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S) (A := R)
      (R := MonoidAlgebra S M)).symm
      (AlgHom.mapValue (Algebra.ofId S (MonoidAlgebra S M)) (e g)) = _
    rw [AlgHom.baseChangePointsMulEquiv_symm_mapValue, e.symm_apply_apply] <;> rfl
  rw [he] at hc
  exact hc

end LocalDensityMass.Foundations.ConradB35
