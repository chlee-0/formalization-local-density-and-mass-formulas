import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureFibreSpecGroup
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreBaseChangeBasis
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-! # The quotient inclusion into the closure fibre

For an affine group `G` over a field `k` with finite-type global ring (and
`coordinateGroup G`), a field `K/k`, the TauCeti base change
`H_K = FiniteTypeCommHopfAlgCat.baseChange (K := K) (nativeFT (globalRing G))`, ANY Hopf ideal
`I` of `H_K` and the TauCeti quotient `Q = FiniteTypeCommHopfAlgCat.quotient H_K I`:
* `nativeQuotientMap G K I : K ⊗[k] globalRing G →ₐ[K] Q`: TauCeti's quotient bialgebra map
 `toBialgHom (mkQuotient H_K I)`, read on the carrier;
* `nativeQuotientMap_counit`, `nativeQuotientMap_comul`: it intertwines the counit and
 comultiplication of `Q` with the base-changed maps `baseChangeCounit (counit Γ(G))` and
 `baseChangeComul (comultiplication Γ(G))` (Mathlib `BialgHom` lemmas and base change comparison for bialgebra maps at TauCeti's
 bundled instances);
* `isMonHom_closureQuotientInclusion`: hence the composite
 `affine Q → affine (K ⊗[k] Γ(G)) ≅ G_K` is a group homomorphism from `specGroup Q` to the
 pulled-back group. No compatibility is assumed by the caller.

Whole ideals. No reducedness or characteristic restriction is used.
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

/-- The coordinate group of the group `G` on its global ring. -/
local instance quotientCoordinateGroupCentre :
    GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
      (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
  LocalDensityMass.AffineFieldFlat.coordinateGroup G

-- The pulled-back group on the fibre of `G` over `K` (base change group comparison's constant).
attribute [local instance] closureGroupCentre

/-- The TauCeti base change of the finite-type Hopf algebra of `G`. -/
abbrev nativeBaseChangeFT : FiniteTypeCommHopfAlgCat.{u, u} K :=
  FiniteTypeCommHopfAlgCat.baseChange (K := K)
    (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G))

variable (I : HopfIdeal K (nativeBaseChangeFT G K))

/-- TauCeti's quotient bialgebra map, read on the carrier `K ⊗[k] Γ(G)`. -/
def nativeQuotientMap :
    K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G →ₐ[K]
      FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I :=
  (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.mkQuotient (nativeBaseChangeFT G K) I) :
    nativeBaseChangeFT G K →ₐ[K] FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)

/-- The quotient map intertwines the counit of `Q` with the base-changed
counit. -/
theorem nativeQuotientMap_counit :
    (Bialgebra.counitAlgHom K (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)).comp
        (nativeQuotientMap G K I) =
      baseChangeCounit (K := K)
        (LocalDensityMass.AffineEtaleReduction.counit (A := k)
          (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
  (BialgHom.counitAlgHom_comp (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.mkQuotient (nativeBaseChangeFT G K) I))).trans
    (counitAlgHom_baseChange (k := k) (K := K)
      (Q := nativeHopfAlgCat (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)))

/-- The quotient map intertwines the comultiplication of `Q` with the base-changed comultiplication. -/
theorem nativeQuotientMap_comul :
    (Bialgebra.comulAlgHom K (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)).comp
        (nativeQuotientMap G K I) =
      (Algebra.TensorProduct.map (nativeQuotientMap G K I) (nativeQuotientMap G K I)).comp
        (baseChangeComul (K := K)
          (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k)
            (LocalDensityMass.NaiveOrthogonal.globalRing G))) :=
  (BialgHom.map_comp_comulAlgHom (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.mkQuotient (nativeBaseChangeFT G K) I))).symm.trans
    (congrArg
      (fun d : nativeBaseChangeFT G K →ₐ[K] nativeBaseChangeFT G K ⊗[K] nativeBaseChangeFT G K =>
        (Algebra.TensorProduct.map (nativeQuotientMap G K I) (nativeQuotientMap G K I)).comp d)
      (comulAlgHom_baseChange (k := k) (K := K)
        (Q := nativeHopfAlgCat (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G))))

/-- The quotient inclusion `affine Q → G_K` is a group homomorphism from the
Spec group of `Q` to the pulled-back group. -/
theorem isMonHom_closureQuotientInclusion :
    letI := specGroup (K := K) (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)
    IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
      (closureFibreIso G K).hom) :=
  isMonHom_closureInclusion G K _ (nativeQuotientMap G K I) (nativeQuotientMap_counit G K I)
    (nativeQuotientMap_comul G K I)

end

end LocalDensityMass.Foundations.ReductiveGroups
