import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Geometry.Smoothening.GroupSmoothDescent
import LocalDensityMass.Geometry.Smoothening.CotangentFaithfulDescent

/-! Reduced finite-type affine groups over finite fields are smooth.
Geometric smoothness kills H1 through faithful scalar comparison; invariant
differentials supply the separate projectivity hypothesis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct MonoidalCategory
universe u
namespace LocalDensityMass.FiniteFieldReducedGroupSmooth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left]
  [LocallyOfFiniteType E.hom] [IsReduced E.left] [GrpObj E]

/-- Gamma algebra is Smooth over the finite field. -/
theorem global_smooth : Algebra.Smooth k (NaiveOrthogonal.globalRing E) := by
  let R := NaiveOrthogonal.globalRing E
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType E
  letI : Algebra.FinitePresentation k R := (Algebra.FinitePresentation.of_finiteType (R := k) (A := R)).mp
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : _root_.IsReduced R := inferInstance
  letI : GrpObj (AffineEtaleReduction.affine (A := k) R) := AffineFieldFlat.coordinateGroup E
  let K := AlgebraicClosure k
  let T := K ⊗[k] R
  letI : _root_.IsReduced T := FiniteFieldReducedTensor.reduced k K R
  letI : GrpObj (AffineEtaleReduction.affine (A := K) T) :=
    GroupSmoothDescent.leftTensorGroup R K
  letI : Algebra.FiniteType K T := inferInstance
  letI : IsAffine (AffineEtaleReduction.affine (A := K) T).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of T)))
  letI : IsReduced (AffineEtaleReduction.affine (A := K) T).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of T)))
  haveI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := K) T).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : Smooth (AffineEtaleReduction.affine (A := K) T).hom :=
    AffineReducedField.smooth _
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K T))) :=
    inferInstanceAs (Smooth (AffineEtaleReduction.affine (A := K) T).hom)
  letI : Algebra.Smooth K T :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  letI : Subsingleton (Algebra.H1Cotangent k R) := CotangentFaithfulDescent.h1_subsingleton K
  letI : Module.Free R Ω[R⁄k] := affineGroupKaehler_free R
  letI : Algebra.FormallySmooth k R := ⟨inferInstance,inferInstance⟩
  exact ⟨inferInstance,inferInstance⟩

/-- The entire same scheme structure map is Smooth, without a supplied
geometric reducedness/smoothness hypothesis. -/
theorem smooth : Smooth E.hom := by
  letI := global_smooth E
  haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (NaiveOrthogonal.globalRing E)))) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  rw [← ComponentAffine.globalIso_structure E]
  infer_instance
end LocalDensityMass.FiniteFieldReducedGroupSmooth
