import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelTargetGroup
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.MuLSplit
import LocalDensityMass.Geometry.Kernel.SchemeKernel.SplitMuPrimeLift

/-! Relative spectrum for the affine group and the polynomial roots
of unity in the split odd-prime lift. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section05

open AffineEtaleReduction PolynomialCyclicSplit
open Foundations.ConradB35

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
  [GrpObj (affine (A := A) R)]

variable {O : Type u} [CommRing O] [Algebra A O]

variable [Nontrivial O] (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))

/-- Contravariance of relative spectrum identifies the polynomial group
homomorphisms with the Hopf maps used in the diagonalizable corollary. -/
def conradMuHomEquiv :
    letI := schemeGroup l a ha hu
    (TauCeti.CommHopfAlgCat.baseChange (K := O) (centerCoordinateHopf (A := A) R) ⟶ muLHopf O l) ≃
      (Grp.mk (scheme (O := O) l) ⟶ conradTargetGroup (A := A) (O := O) R) := by
  letI := schemeGroup l a ha hu
  let G := TauCeti.CommHopfAlgCat.baseChange (K := O) (centerCoordinateHopf (A := A) R)
  exact (CategoryTheory.opEquiv (op (muLHopf O l)) (op G)).symm.trans
    ((AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of O)).homEquiv.trans
      ((muLGroupIso l a ha hu).homCongr (conradTargetGroupIso (A := A) (O := O) R).symm))

theorem conradMuHomEquiv_coordinates
    (f : TauCeti.CommHopfAlgCat.baseChange (K := O) (centerCoordinateHopf (A := A) R) ⟶ muLHopf O l)
    (r : R) :
    muPolynomialEquiv l (splitMuCoordinates (A := A) R l ((conradMuHomEquiv (A := A) R l a ha hu) f).hom.hom r) =
      f.hom (1 ⊗ₜ[A] r) := by
  let S := coordinate (O := O) l
  letI scalarAlgebra : Algebra A S := ((algebraMap O S).comp (algebraMap A O)).toAlgebra
  letI scalarSmul : SMul A S := Algebra.toSMul
  letI coefficientSmul : SMul O S := Algebra.toSMul
  letI scalarModule : Module A S := Algebra.toModule
  letI coefficientModule : Module O S := Algebra.toModule
  letI scalarTower : IsScalarTower A O S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F := ((conradMuHomEquiv (A := A) R l a ha hu) f).hom.hom
  let γ : R →ₐ[A] S := ((muPolynomialEquiv (A := O) l).symm.toAlgHom.restrictScalars A).comp
    ((f.hom.toAlgHom.restrictScalars A).comp Algebra.TensorProduct.includeRight)
  have h : IntegralCyclicScheme.points (A := A) R O S F = affineMap γ := by
    apply Over.OverMorphism.ext
    refine (IntegralCyclicScheme.points_apply (A := A) R O S F).trans ?_
    change (muLGroupIso l a ha hu).inv.hom.hom.left ≫
      ((hopfSpec (CommRingCat.of O)).map f.op).hom.hom.left ≫
      (conradTargetGroupIso (A := A) (O := O) R).inv.hom.hom.left ≫ _ = _
    change (muLGroupIso l a ha hu).inv.hom.hom.left ≫
      Spec.map (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) ≫
      (conradTargetGroupIso (A := A) (O := O) R).inv.hom.hom.left ≫ _ = _
    refine (congrArg (fun q : Spec (CommRingCat.of (O ⊗[A] R)) ⟶ Spec (CommRingCat.of R) =>
      (muLGroupIso l a ha hu).inv.hom.hom.left ≫
        Spec.map (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) ≫ q)
      (conradTargetGroupIso_inv_fst (A := A) (O := O) R)).trans ?_
    have hμ : (muLGroupIso l a ha hu).inv.hom.hom.left =
        Spec.map (CommRingCat.ofHom (muPolynomialEquiv (A := O) l).symm.toAlgHom.toRingHom) :=
      rfl
    rw [hμ]
    let α : CommRingCat.of R ⟶ CommRingCat.of (O ⊗[A] R) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[A] O ⊗[A] R).toRingHom
    let β : CommRingCat.of (O ⊗[A] R) ⟶ CommRingCat.of (muLHopf O l) :=
      CommRingCat.ofHom f.hom.toAlgHom.toRingHom
    let δ : CommRingCat.of (muLHopf O l) ⟶ CommRingCat.of S :=
      CommRingCat.ofHom (muPolynomialEquiv (A := O) l).symm.toAlgHom.toRingHom
    change Spec.map δ ≫ (Spec.map β ≫ Spec.map α) = Spec.map (CommRingCat.ofHom γ.toRingHom)
    have hγ₀ : (α ≫ β) ≫ δ = CommRingCat.ofHom γ.toRingHom :=
      CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
    exact (congrArg (fun k => Spec.map δ ≫ k) (Spec.map_comp α β).symm).trans
      ((Spec.map_comp (α ≫ β) δ).symm.trans (congrArg Spec.map hγ₀))
  have hγ : coordinates (A := A) R (IntegralCyclicScheme.points (A := A) R O S F) = γ :=
    (congrArg (coordinates (A := A) R) h).trans (coordinates_affineMap (A := A) R γ)
  change muPolynomialEquiv l (coordinates R (IntegralCyclicScheme.points (A := A) R O S F) r) = _
  rw [hγ]
  exact (muPolynomialEquiv l).apply_symm_apply _

end LocalDensityMass.Manuscript.Section05
