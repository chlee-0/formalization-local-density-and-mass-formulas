import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelGroup
import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelGroupTransport
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelSpectrumProjection

/-! The affine target of the split odd-prime lift is the relative spectrum of the
scalar-extended Hopf algebra. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section05

open AffineEtaleReduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R]
  [originalGroup : GrpObj (affine (A := A) R)]
variable {O : Type u} [CommRing O] [Algebra A O]

def conradTargetGroup :
    Grp (Over (Spec (CommRingCat.of O))) :=
  letI := IntegralCyclicScheme.targetGroup (A := A) R O
  Grp.mk (IntegralCyclicScheme.target (A := A) R O)

/-- The spectrum of the scalar-extended Hopf algebra is the pullback for the split odd-prime lift. -/
def conradTargetGroupIso :
    conradTargetGroup (A := A) (O := O) R ≅ (hopfSpec (CommRingCat.of O)).obj
      (op (TauCeti.CommHopfAlgCat.baseChange (K := O) (centerCoordinateHopf (A := A) R))) :=
  let H := @centerCoordinateHopf A _ R _ _ originalGroup
  let i := @groupIso A _ R _ _ originalGroup
  let native : GrpObj (affine (A := A) R) :=
    ((hopfSpec (CommRingCat.of A)).obj (op H)).grp
  groupIsoOfMappedIdentity
    (Over.pullback (IntegralCyclicScheme.scalarMap (A := A) O))
    (g := originalGroup) (g' := native) i rfl
    (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := A) (S := O) H)

theorem conradTargetGroupIso_inv_fst :
    (conradTargetGroupIso (A := A) (O := O) R).inv.hom.hom.left ≫
      pullback.fst (affine (A := A) R).hom (IntegralCyclicScheme.scalarMap (A := A) O) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      R →ₐ[A] O ⊗[A] R).toRingHom) := by
  let H := @centerCoordinateHopf A _ R _ _ originalGroup
  let i := @groupIso A _ R _ _ originalGroup
  let native : GrpObj (affine (A := A) R) :=
    ((hopfSpec (CommRingCat.of A)).obj (op H)).grp
  let P := Over.pullback (IntegralCyclicScheme.scalarMap (A := A) O)
  let j := TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := A) (S := O) H
  let π := pullback.fst (affine (A := A) R).hom (IntegralCyclicScheme.scalarMap (A := A) O)
  have h : (@conradTargetGroupIso A _ R _ _ originalGroup O _ _).inv.hom.hom =
      j.inv.hom.hom :=
    groupIsoOfMappedIdentity_inv P (g := originalGroup) (g' := native) i rfl j
  have hproj : j.inv.hom.hom.left ≫ π =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        R →ₐ[A] O ⊗[A] R).toRingHom) :=
    hopfBaseChange_inv_fst (A := A) (O := O) H
  exact Eq.trans (congrArg (fun f => f.left ≫ π) h) hproj

end LocalDensityMass.Manuscript.Section05
