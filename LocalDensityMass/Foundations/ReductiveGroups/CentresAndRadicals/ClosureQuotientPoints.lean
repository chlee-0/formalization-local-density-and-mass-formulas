import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.AffinePointsConvolution
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientInclusion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! # Points of the closure fibre and of the quotient as TauCeti points

Let `G` over `k` have finite-type global ring and
group structure `coordinateGroup G`. Let `K/k`, `H_K = nativeBaseChangeFT G K`, ANY Hopf ideal `I` of `H_K`,
the TauCeti quotient `Q`, `θ = nativeQuotientMap G K I` and
`ι = affineMap θ ≫ (closureFibreIso G K).hom`. For every `X : Over (Base K)`:
* `closurePointsMulEquiv G K X : (X ⟶ G_K) ≃* WithConv (H_K →ₐ[K] globalRing X)`: the pulled-back group's `X`-points are TauCeti's convolution points of `H_K` at `globalRing X`
 (built from the product formula, base change group comparison and base change comparison for bialgebra maps. No Bialgebra instance on the
 ambient `K ⊗[k] Γ(G)`);
* `quotientPointsMulEquiv G K I X : (X ⟶ affine Q) ≃* WithConv (Q →ₐ[K] globalRing X)`;
* `closurePointsMulEquiv_pointHom`: composing with `ι` is TauCeti's `quotientPointsHom`
 (precomposition with the quotient map) at `A = CommAlgCat.of K (globalRing X)`.

Whole ideals. No reducedness, flatness or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k)))
  [GrpObj G] [IsAffine G.left] [Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G)]
  (K : Type u) [Field K] [Algebra k K]

-- The same groups as base change group comparison: pulled-back group, coordinate group, LeftTensor group.
attribute [local instance] closureGroupCentre closureCoordinateGroupCentre leftTensorGroupCentre

section Closure

variable (X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K)))

/-- The points of `K ⊗[k] Γ(G)` over every `X`, with the DECLARED codomain
`H_K →ₐ[K] globalRing X`. The declared type fixes
the instance path, so `WithConv.toConv` sees TauCeti's bundled `H_K` and its convolution. -/
def closureAlgHomEquiv :
    (X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K)
        (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)) ≃
      (nativeBaseChangeFT G K →ₐ[K] LocalDensityMass.NaiveOrthogonal.globalRing X) :=
  LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv
    (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G) X

/-- The LeftTensor product of points, read as convolution of `H_K`-points. -/
theorem leftTensorPoints_mul
    (a b : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)) :
    WithConv.toConv (closureAlgHomEquiv G K X (a * b)) =
      WithConv.toConv (closureAlgHomEquiv G K X a) *
        WithConv.toConv (closureAlgHomEquiv G K X b) := by
  -- Product formula and LeftTensor comultiplication, ambient types
  have h1 := affineOverHomEquiv_mul
    (C := K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G) a b
  rw [leftTensor_comultiplication, ← Algebra.TensorProduct.lmul'_comp_map,
    AlgHom.comp_assoc] at h1
  -- base change comparison for bialgebra maps at TauCeti's bundled `H_K`
  have h3 := congrArg
    (fun d : nativeBaseChangeFT G K →ₐ[K] nativeBaseChangeFT G K ⊗[K] nativeBaseChangeFT G K =>
      (Algebra.TensorProduct.lmul' (S := LocalDensityMass.NaiveOrthogonal.globalRing X) K).comp
        ((Algebra.TensorProduct.map (closureAlgHomEquiv G K X a)
          (closureAlgHomEquiv G K X b)).comp d))
    (comulAlgHom_baseChange (k := k) (K := K)
      (Q := nativeHopfAlgCat (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)))
  have h : closureAlgHomEquiv G K X (a * b) =
      (Algebra.TensorProduct.lmul' (S := LocalDensityMass.NaiveOrthogonal.globalRing X) K).comp
        ((Algebra.TensorProduct.map (closureAlgHomEquiv G K X a)
          (closureAlgHomEquiv G K X b)).comp
            (Bialgebra.comulAlgHom K (nativeBaseChangeFT G K))) :=
    h1.trans h3.symm
  rw [AlgHom.convMul_def, WithConv.ofConv_toConv, WithConv.ofConv_toConv]
  exact congrArg WithConv.toConv h

/-- Points of the pulled-back group over every `X` are TauCeti's
convolution points of `H_K` at `globalRing X`. -/
def closurePointsMulEquiv :
    (X ⟶ (Over.pullback (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G) ≃*
      WithConv (nativeBaseChangeFT G K →ₐ[K] LocalDensityMass.NaiveOrthogonal.globalRing X) where
  toFun p := WithConv.toConv (closureAlgHomEquiv G K X (p ≫ (closureFibreIso G K).inv))
  invFun f := (closureAlgHomEquiv G K X).symm f.ofConv ≫ (closureFibreIso G K).hom
  left_inv p := by
    change (closureAlgHomEquiv G K X).symm
        (closureAlgHomEquiv G K X (p ≫ (closureFibreIso G K).inv)) ≫
          (closureFibreIso G K).hom = p
    rw [Equiv.symm_apply_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  right_inv f := by
    change WithConv.toConv (closureAlgHomEquiv G K X
        (((closureAlgHomEquiv G K X).symm f.ofConv ≫ (closureFibreIso G K).hom) ≫
          (closureFibreIso G K).inv)) = f
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.apply_symm_apply,
      WithConv.toConv_ofConv]
  map_mul' p q := by
    haveI := closureFibreIso_hom_isMonHom G K
    haveI : IsMonHom (closureFibreIso G K).inv := CategoryTheory.instIsMonHomInvOfHom _
    have h1 : (p * q) ≫ (closureFibreIso G K).inv =
        (p ≫ (closureFibreIso G K).inv) * (q ≫ (closureFibreIso G K).inv) :=
      MonObj.mul_comp _ _ _
    change WithConv.toConv (closureAlgHomEquiv G K X ((p * q) ≫ (closureFibreIso G K).inv)) =
      WithConv.toConv (closureAlgHomEquiv G K X (p ≫ (closureFibreIso G K).inv)) *
        WithConv.toConv (closureAlgHomEquiv G K X (q ≫ (closureFibreIso G K).inv))
    rw [h1]
    exact leftTensorPoints_mul G K X _ _

theorem closurePointsMulEquiv_apply
    (p : X ⟶ (Over.pullback
      (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G) :
    closurePointsMulEquiv G K X p =
      WithConv.toConv (closureAlgHomEquiv G K X (p ≫ (closureFibreIso G K).inv)) := rfl

end Closure

section Quotient

variable (I : HopfIdeal K (nativeBaseChangeFT G K))

/-- The Spec group of the TauCeti quotient `Q`, on `affine Q` only. -/
local instance quotientSpecGroupCentre :
    GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :=
  specGroup (K := K) (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)

/-- The quotient inclusion is a group homomorphism. -/
local instance closureQuotientInclusionMonHomCentre :
    IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
      (closureFibreIso G K).hom) :=
  isMonHom_closureQuotientInclusion G K I

variable (X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K)))

/-- Points of the Spec group of `Q` over every `X` are TauCeti's convolution
points of `Q` at `globalRing X`. -/
def quotientPointsMulEquiv :
    (X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K)
        (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) ≃*
      WithConv (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I →ₐ[K]
        LocalDensityMass.NaiveOrthogonal.globalRing X) :=
  pointsMulEquiv (K := K) (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)
    (comultiplication_specGroup (K := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) X

theorem quotientPointsMulEquiv_apply
    (p : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :
    quotientPointsMulEquiv G K I X p =
      WithConv.toConv (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv
        (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I) X p) := rfl

/-- Composing with the quotient inclusion `ι` is TauCeti's
`quotientPointsHom` at `A = CommAlgCat.of K (globalRing X)`, for every `X`. -/
theorem closurePointsMulEquiv_pointHom
    (p : X ⟶ LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :
    closurePointsMulEquiv G K X (LocalDensityMass.GroupSchemeKernel.pointHom
        (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
          (closureFibreIso G K).hom) X p) =
      TauCeti.CommHopfAlgCat.quotientPointsHom (nativeBaseChangeFT G K).obj I
        (CommAlgCat.of K (LocalDensityMass.NaiveOrthogonal.globalRing X))
        (quotientPointsMulEquiv G K I X p) := by
  have h : closureAlgHomEquiv G K X
      ((p ≫ (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
        (closureFibreIso G K).hom)) ≫ (closureFibreIso G K).inv) =
      (LocalDensityMass.NaiveOrthogonal.affineOverHomEquiv
        (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I) X p).comp
        (nativeQuotientMap G K I) := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact affineOverHomEquiv_affineMap p (nativeQuotientMap G K I)
  rw [show LocalDensityMass.GroupSchemeKernel.pointHom
      (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
        (closureFibreIso G K).hom) X p =
      p ≫ (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
        (closureFibreIso G K).hom) from rfl,
    closurePointsMulEquiv_apply, TauCeti.CommHopfAlgCat.quotientPointsHom_apply,
    quotientPointsMulEquiv_apply, WithConv.ofConv_toConv]
  exact congrArg WithConv.toConv h

end Quotient

end

end LocalDensityMass.Foundations.ReductiveGroups
