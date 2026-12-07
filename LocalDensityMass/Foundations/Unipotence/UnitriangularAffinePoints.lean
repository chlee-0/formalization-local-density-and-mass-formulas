import LocalDensityMass.Foundations.Unipotence.UnitriangularScheme
import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupCoalgebra

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.Unitriangular
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [CommRing k] (N : ℕ)
local instance nativeUTGroup : GrpObj (object k N) := groupObject k N
local instance nativeGLGroup : GrpObj (glObject k N) := NaiveOrthogonal.groupObject (0 : Matrix (Fin N) (Fin N) k)
local instance nativeInclusionHom : IsMonHom (inclusion k N) := inclusion_isMonHom k N

theorem scheme_inclusion_points (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ object k N) :
    NaiveOrthogonal.affinePointsMulEquiv (0 : Matrix (Fin N) (Fin N) k) T (p ≫ inclusion k N) =
      (represented (coordinates (Ring k N) p)).val := by
  let C := Ring k N
  let B := GLRing k N
  let q : B →ₐ[k] C := quotient k N
  let a : C →ₐ[k] T := coordinates C p
  have ha : affineMap a = p := affineMap_coordinates C p
  have hc := AffineEtaleReduction.affineMap_comp (A := k) (T := B) (U := C) (V := T) q a
  have hp : p ≫ inclusion k N = NaiveOrthogonal.affinePoint
      (0 : Matrix (Fin N) (Fin N) k) (a.comp q) :=
    (congrArg (fun z : affine (A := k) T ⟶ affine (A := k) C => z ≫ affineMap q) ha).symm.trans hc.symm
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv (0 : Matrix (Fin N) (Fin N) k) T) hp).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint (0 : Matrix (Fin N) (Fin N) k)
      (a.comp q)).trans rfl)

/-- Scalar point group, with both complete inverse arrays. -/
def affinePointsMulEquiv (T : Type u) [CommRing T] [Algebra k T] :
    (affine (A := k) T ⟶ object k N) ≃* Point k N T where
  toEquiv := (coordinatesEquiv (Ring k N)).trans represented
  map_mul' p q := by
    apply Subtype.ext
    change (represented (coordinates (Ring k N) (p*q))).val =
      (represented (coordinates (Ring k N) p)).val * (represented (coordinates (Ring k N) q)).val
    let e := NaiveOrthogonal.affinePointsMulEquiv (0 : Matrix (Fin N) (Fin N) k) T
    exact (scheme_inclusion_points k N T (p*q)).symm.trans
      ((congrArg e (MonObj.mul_comp p q (inclusion k N))).trans
        ((e.map_mul (p ≫ inclusion k N) (q ≫ inclusion k N)).trans
          (congrArg₂ (fun a b => a*b) (scheme_inclusion_points k N T p)
            (scheme_inclusion_points k N T q))))


 theorem affinePoints_value (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ object k N) :
    affinePointsMulEquiv k N T p = represented (coordinates (Ring k N) p) := rfl

 theorem affinePoints_scalar {T S : Type u} [CommRing T] [Algebra k T]
    [CommRing S] [Algebra k S] (φ : T →ₐ[k] S) (p : affine (A := k) T ⟶ object k N) :
    affinePointsMulEquiv k N S (affineMap φ ≫ p) =
      pointMap φ (affinePointsMulEquiv k N T p) := by
  change represented (coordinates (Ring k N) (affineMap φ ≫ p)) = _
  rw [coordinates_comp,represented_natural]
  rfl

end LocalDensityMass.Unitriangular
