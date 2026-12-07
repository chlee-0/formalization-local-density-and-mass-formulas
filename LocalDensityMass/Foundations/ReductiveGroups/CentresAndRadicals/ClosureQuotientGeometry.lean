import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientInclusion
import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Geometry of the quotient subgroup of the closure fibre

Let `G` be an affine group of finite type over `k` and `K/k` a field extension. For any Hopf
ideal `I` of `H_K = nativeBaseChangeFT G K`, take the TauCeti quotient
`Q = FiniteTypeCommHopfAlgCat.quotient H_K I`, `θ = nativeQuotientMap G K I` and the
inclusion `ι = affineMap θ ≫ (closureFibreIso G K).hom : affine Q ⟶ G_K`. These are the four
geometric fields of the `SchemeLinear.NormalUnipotentSubgroup` for `affine Q` and `ι`:
* `isClosedImmersion_closureQuotientInclusion`: `ι.left` is a closed immersion (θ is surjective);
* `isAffine_closureQuotientObject`: `(affine Q).left` is affine;
* `smooth_closureQuotientObject`: `Algebra.Smooth K Q` (the smooth conjunct of TauCeti
 `smoothUnipotentCommHopfAlgProperty_iff`) gives `Smooth (affine Q).hom`;
* `connectedSpace_closureQuotientObject`: TauCeti `geometricallyConnectedCommHopfAlgProperty K Q.obj`
 gives `ConnectedSpace (affine Q).left` (TauCeti `geometricallyConnectedCommHopfAlgProperty.
  connectedSpace`).

The geometric properties use the whole ideals in arbitrary characteristic.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

variable {k : Type u} [Field k] (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k)))
  [GrpObj G] [IsAffine G.left] [Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G)]
  (K : Type u) [Field K] [Algebra k K]
  (I : HopfIdeal K (nativeBaseChangeFT G K))

/-- The quotient inclusion `ι : affine Q ⟶ G_K` is a closed immersion, for ANY
Hopf ideal `I`. -/
theorem isClosedImmersion_closureQuotientInclusion :
    IsClosedImmersion (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
      (closureFibreIso G K).hom).left := by
  have hθ : Function.Surjective (nativeQuotientMap G K I) := by
    intro q
    obtain ⟨h, hh⟩ :=
      _root_.CommHopfAlgCat.mkQuotient_surjective (nativeBaseChangeFT G K).obj I q
    exact ⟨h, hh⟩
  haveI : IsClosedImmersion
      (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I)).left :=
    IsClosedImmersion.spec_of_surjective _ hθ
  haveI : IsIso (closureFibreIso G K).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (closureFibreIso G K).hom))
  rw [Over.comp_left]
  infer_instance

/-- The quotient object `affine Q` has affine underlying scheme. -/
theorem isAffine_closureQuotientObject :
    IsAffine (LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of
    (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I))))

/-- If `Q` is smooth over `K` (the smooth conjunct of TauCeti's smooth-unipotent
property), the structure morphism of `affine Q` is smooth. -/
theorem smooth_closureQuotientObject
    (h : Algebra.Smooth K (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :
    Smooth (LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr h

/-- If `Q` is geometrically connected in TauCeti's sense, `affine Q` is connected. -/
theorem connectedSpace_closureQuotientObject
    (h : geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I).obj) :
    ConnectedSpace (LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)).left := by
  have hc := TauCeti.geometricallyConnectedCommHopfAlgProperty.connectedSpace (k := K)
    (H := (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I).obj) h
  exact hc

end

end LocalDensityMass.Foundations.ReductiveGroups
