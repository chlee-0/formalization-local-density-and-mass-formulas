import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.RingTheory.Bialgebra.Convolution

/-! # Points of an affine group over every scheme as convolution points

For a field `K`, a group on `AffineEtaleReduction.affine (A := K) C` and every
`X : Over (Base K)`, with the same `globalRing X` and its existing algebra structure:
* `affineOverHomEquiv_affineMap`: post-composition by `affineMap φ` is precomposition by `φ`;
* `unitPoint`, `eq_unitPoint_comp`: every point factors through `affine (globalRing X)`;
* `affineOverHomEquiv_mul`, `affineOverHomEquiv_one`: the group law on `X`-points is the
 product of algebra maps through the extracted comultiplication and counit;
* `pointsMulEquiv`: when these maps are the maps of a bialgebra structure on `C`, the
 `X`-points form a group isomorphic to Mathlib's convolution points `WithConv (C →ₐ[K] Γ(X))`.

Only the extracted maps of the given group are used (no Gamma-transported Hopf structure).
No finiteness, reducedness or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {K : Type u} [Field K]

section CoordinateAlgebra

/-- Post-composition by `affineMap φ` is precomposition by `φ`, over every test `X`. -/
theorem affineOverHomEquiv_affineMap {T C : Type u} [CommRing T] [Algebra K T] [CommRing C]
    [Algebra K C] {X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K))}
    (x : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K) T) (φ : C →ₐ[K] T) :
    LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X
        (x ≫ LocalDensityMass.AffineEtaleReduction.affineMap φ) =
      (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv T X x).comp φ := by
  apply AlgHom.ext
  intro c
  exact congrArg
    (fun ψ : CommRingCat.of C ⟶ LocalDensityMass.NaiveOrthogonal.globalRing X => ψ c)
    (LocalDensityMass.NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of C)
      (CommRingCat.of T) x.left (CommRingCat.ofHom φ.toRingHom))

/-- The universal point of `X`, valued in its global ring. -/
def unitPoint (X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K))) :
    X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (LocalDensityMass.NaiveOrthogonal.globalRing X) :=
  (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv
    (LocalDensityMass.NaiveOrthogonal.globalRing X) X).symm (AlgHom.id K _)

theorem affineOverHomEquiv_unitPoint (X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K))) :
    LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv
        (LocalDensityMass.NaiveOrthogonal.globalRing X) X (unitPoint X) = AlgHom.id K _ :=
  Equiv.apply_symm_apply _ _

/-- Every point of an affine target factors through `affine (globalRing X)`. -/
theorem eq_unitPoint_comp {C : Type u} [CommRing C] [Algebra K C]
    {X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K))}
    (x : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K) C) :
    x = unitPoint X ≫ LocalDensityMass.AffineEtaleReduction.affineMap
      (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X x) := by
  apply (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X).injective
  rw [affineOverHomEquiv_affineMap, affineOverHomEquiv_unitPoint, AlgHom.id_comp]

variable {C : Type u} [CommRing C] [Algebra K C]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := K) C)]
  {X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K))}

/-- Over every test `X`, the product of points is the product of algebra maps
through the extracted comultiplication. -/
theorem affineOverHomEquiv_mul
    (p q : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K) C) :
    LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X (p * q) =
      (Algebra.TensorProduct.lift (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X p)
          (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X q)
          (fun _ _ => Commute.all _ _)).comp
        (LocalDensityMass.AffineEtaleReduction.comultiplication (A := K) C) := by
  have h : p * q = unitPoint X ≫
      (LocalDensityMass.AffineEtaleReduction.affineMap
          (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X p) *
        LocalDensityMass.AffineEtaleReduction.affineMap
          (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X q)) := by
    rw [MonObj.comp_mul, ← eq_unitPoint_comp p, ← eq_unitPoint_comp q]
  rw [h, ← LocalDensityMass.AffineEtaleReduction.affineMap_coordinates C
      (LocalDensityMass.AffineEtaleReduction.affineMap
          (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X p) *
        LocalDensityMass.AffineEtaleReduction.affineMap
          (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X q)),
    affineOverHomEquiv_affineMap, affineOverHomEquiv_unitPoint, AlgHom.id_comp,
    LocalDensityMass.AffineEtaleReduction.coordinates_mul,
    LocalDensityMass.AffineEtaleReduction.coordinates_affineMap,
    LocalDensityMass.AffineEtaleReduction.coordinates_affineMap]

/-- Over every test `X`, the unit point is the extracted counit. -/
theorem affineOverHomEquiv_one :
    LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X
        (1 : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K) C) =
      (Algebra.ofId K (LocalDensityMass.NaiveOrthogonal.globalRing X)).comp
        (LocalDensityMass.AffineEtaleReduction.counit (A := K) C) := by
  have h : (1 : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K) C) =
      unitPoint X ≫ (1 : LocalDensityMass.AffineEtaleReduction.affine (A := K)
        (LocalDensityMass.NaiveOrthogonal.globalRing X) ⟶
          LocalDensityMass.AffineEtaleReduction.affine (A := K) C) :=
    (MonObj.comp_one _).symm
  rw [h, ← LocalDensityMass.AffineEtaleReduction.affineMap_coordinates C
      (1 : LocalDensityMass.AffineEtaleReduction.affine (A := K)
        (LocalDensityMass.NaiveOrthogonal.globalRing X) ⟶
          LocalDensityMass.AffineEtaleReduction.affine (A := K) C),
    affineOverHomEquiv_affineMap, affineOverHomEquiv_unitPoint, AlgHom.id_comp,
    LocalDensityMass.AffineEtaleReduction.coordinates_one]

end CoordinateAlgebra

section Bialg

variable (C : Type u) [CommRing C] [Bialgebra K C]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := K) C)]
  (hΔ : LocalDensityMass.AffineEtaleReduction.comultiplication (A := K) C =
    Bialgebra.comulAlgHom K C)
  (X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K)))

/-- When the extracted comultiplication of the group on `affine C` is the
comultiplication of a bialgebra structure on `C`, the `X`-points over every test `X` form a group
isomorphic to the convolution points `WithConv (C →ₐ[K] globalRing X)`. -/
def pointsMulEquiv :
    (X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K) C) ≃*
      WithConv (C →ₐ[K] LocalDensityMass.NaiveOrthogonal.globalRing X) where
  toFun p := WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X p)
  invFun f := (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X).symm f.ofConv
  left_inv p := by
    change (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X).symm
      (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X p) = p
    exact Equiv.symm_apply_apply _ _
  right_inv f := by
    change WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X
      ((LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X).symm f.ofConv)) = f
    rw [Equiv.apply_symm_apply, WithConv.toConv_ofConv]
  map_mul' p q := by
    change WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X (p * q)) =
      WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X p) *
        WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X q)
    rw [AlgHom.convMul_def, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
      affineOverHomEquiv_mul, hΔ, ← AlgHom.comp_assoc, Algebra.TensorProduct.lmul'_comp_map]

theorem pointsMulEquiv_apply (p : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K) C) :
    pointsMulEquiv C hΔ X p =
      WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X p) := rfl

/-- The counit statement in convolution form: the unit point is the convolution
unit when the counit is the bialgebra counit. -/
theorem pointsMulEquiv_one_eq
    (hε : LocalDensityMass.AffineEtaleReduction.counit (A := K) C = Bialgebra.counitAlgHom K C) :
    WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv C X 1) =
      (1 : WithConv (C →ₐ[K] LocalDensityMass.NaiveOrthogonal.globalRing X)) := by
  rw [affineOverHomEquiv_one, hε, AlgHom.convOne_def]

end Bialg

end

end LocalDensityMass.Foundations.ReductiveGroups
