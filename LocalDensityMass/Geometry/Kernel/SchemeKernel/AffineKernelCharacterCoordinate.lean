import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelCharacterDescent
import LocalDensityMass.Foundations.Unipotence.GaExtensionSection
import LocalDensityMass.Foundations.Unipotence.GaGraphPushout

/-! Regular character-translation coordinate on the affine source.
It is normalized at the unit but is not claimed primitive or a group map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelCharacterCoordinate
open AffineEtaleReduction AffineGaExtensionDescent AffineKernelCharacterDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance coordinateGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) R S)]
  {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (n : N ⟶ affine (A := k) S) [IsMonHom n]
  (hk : IsPullback n (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]
  (s : S) (hs : tensorDifference R S n hk φ = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1)

include hs in
/-- The same descended scalar controls the affine pair of points. -/
theorem affine_difference {T : Type u} [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (a b : S →ₐ[R] T) :
    KernelCharacterDifference.character (projection (k := k) R S) n hk φ
      (point R S a) (point R S b) (same_fibre R S a b) =
    (point R S b ≫ AffinePrimitiveAdditiveMap.map S s) *
      (point R S a ≫ AffinePrimitiveAdditiveMap.map S s)⁻¹ := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k (affine (A := k) T)).injective
  apply Multiplicative.toAdd.injective
  rw [AdditiveGroupScheme.schemePoints_mul,map_inv]
  change KernelCharacterDifference.value (projection (k := k) R S) n hk φ
    (point R S a) (point R S b) (same_fibre R S a b) = _ - _
  rw [KernelCharacterDifference.scalar_global,AffinePrimitiveAdditiveMap.point_value,
    AffinePrimitiveAdditiveMap.point_value]
  simp only [point,AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap,AlgHom.comp_apply,
    AlgHom.restrictScalars_apply]
  rw [← map_sub]
  exact congrArg (NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _))
    (coordinate_evaluate R S n hk φ s hs a b)

include hs in
/-- Entire difference on every scheme, using its global scalar maps.
No receiving affine,flat,reduced or field restriction is introduced. -/
theorem scheme_difference (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) S) (h : p ≫ projection (k := k) R S = q ≫ projection (k := k) R S) :
    KernelCharacterDifference.character (projection (k := k) R S) n hk φ p q h =
      (q ≫ AffinePrimitiveAdditiveMap.map S s)*(p ≫ AffinePrimitiveAdditiveMap.map S s)⁻¹ := by
  let β : R →ₐ[k] NaiveOrthogonal.globalRing X :=
    NaiveOrthogonal.affineOverHomEquiv R X (p ≫ projection (k := k) R S)
  letI : Algebra R (NaiveOrthogonal.globalRing X) := β.toRingHom.toAlgebra
  letI : IsScalarTower k R (NaiveOrthogonal.globalRing X) :=
    IsScalarTower.of_algebraMap_eq (fun a => (β.commutes a).symm)
  let a (v : X ⟶ affine (A := k) S) (hv : v ≫ projection (k := k) R S = p ≫ projection (k := k) R S) :
      S →ₐ[R] NaiveOrthogonal.globalRing X := {
    __ := (NaiveOrthogonal.affineOverHomEquiv S X v).toRingHom
    commutes' r := by
      change (NaiveOrthogonal.affineOverHomEquiv S X v) (algebraMap R S r) = β r
      calc
        _ = (NaiveOrthogonal.affineOverHomEquiv R X (v ≫ projection (k := k) R S)) r :=
          (AlgHom.congr_fun (ComponentAffine.coordinates_spec_comp R S X v (IsScalarTower.toAlgHom k R S)) r).symm
        _ = β r := congrArg (fun z => (NaiveOrthogonal.affineOverHomEquiv R X z) r) hv }
  have recover (v : X ⟶ affine (A := k) S)
      (hv : v ≫ projection (k := k) R S = p ≫ projection (k := k) R S) :
      globalUnitOver X ≫ point R S (a v hv) = v := by
    have he : (a v hv).restrictScalars k = NaiveOrthogonal.affineOverHomEquiv S X v := by
      apply AlgHom.ext
      intro z
      rfl
    rw [point,he]
    change globalUnitOver X ≫ globalPointsEquiv S X v = v
    have hr := (globalPointsEquiv_symm_apply S X (globalPointsEquiv S X v)).symm
    rw [Equiv.symm_apply_apply] at hr
    exact hr
  have he := congrArg (fun z => globalUnitOver X ≫ z)
    (affine_difference R S n hk φ s hs (a p rfl) (a q h.symm))
  simpa only [KernelCharacterDifference.character_comp,MonObj.comp_mul,GrpObj.comp_inv,
    ← Category.assoc,recover] using he

/-- Normalize only the scheme coordinate,not the group law. -/
def regularMap : affine (A := k) S ⟶ AdditiveGroupScheme.object k :=
  GroupSchemeSection.normalize (AffinePrimitiveAdditiveMap.map S s)

theorem regularMap_unit : η[affine (A := k) S] ≫ regularMap S s = η[AdditiveGroupScheme.object k] :=
  GroupSchemeSection.normalize_unit _

theorem regularMap_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    (1 : X ⟶ affine (A := k) S) ≫ regularMap S s = 1 := by
  rw [Hom.one_def,Category.assoc,regularMap_unit,Hom.one_def]

include hs in
/-- Normalization preserves the same whole difference character. -/
theorem regularMap_difference (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) S) (h : p ≫ projection (k := k) R S = q ≫ projection (k := k) R S) :
    KernelCharacterDifference.character (projection (k := k) R S) n hk φ p q h =
      (q ≫ regularMap S s)*(p ≫ regularMap S s)⁻¹ := by
  have hc : q ≫ GroupSchemeSection.unitConstant (AffinePrimitiveAdditiveMap.map S s) =
      p ≫ GroupSchemeSection.unitConstant (AffinePrimitiveAdditiveMap.map S s) := by
    unfold GroupSchemeSection.unitConstant
    simp only [← Category.assoc]
    congr 2
    exact Subsingleton.elim _ _
  rw [scheme_difference R S n hk φ s hs X p q h,regularMap,GroupSchemeSection.normalize,
    MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,GrpObj.comp_inv,hc]
  group

include hs in
/-- Every kernel translation has the expected character increment. -/
theorem regularMap_action (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) S) (a : X ⟶ N) :
    (p*(a ≫ n)) ≫ regularMap S s = (p ≫ regularMap S s)*(a ≫ φ) := by
  have h : p ≫ projection (k := k) R S = (p*(a ≫ n)) ≫ projection (k := k) R S := by
    rw [MonObj.mul_comp,Category.assoc,KernelCharacterDifference.kernel_identity _ n hk,MonObj.comp_one,mul_one]
  have ha : a = KernelCharacterDifference.difference (projection (k := k) R S) n hk p (p*(a ≫ n)) h := by
    apply KernelCharacterDifference.difference_unique
    group
  have hd := regularMap_difference R S n hk φ s hs X p (p*(a ≫ n)) h
  change KernelCharacterDifference.difference _ n hk _ _ _ ≫ φ = _ at hd
  rw [← ha] at hd
  calc
    _ = (((p*(a ≫ n)) ≫ regularMap S s)*(p ≫ regularMap S s)⁻¹)*(p ≫ regularMap S s) :=
      by group
    _ = (a ≫ φ)*(p ≫ regularMap S s) := by rw [← hd]
    _ = _ := GaGraphPushout.point_comm X _ _

include hs in
/-- The whole kernel restriction,including every infinitesimal point. -/
theorem regularMap_kernel : n ≫ regularMap S s = φ := by
  have h := regularMap_action R S n hk φ s hs N (1 : N ⟶ affine (A := k) S) (𝟙 N)
  simpa only [Category.id_comp,one_mul,regularMap_one] using h

include hk in
/-- Source faithful flatness supplies a normalized regular extension.
No multiplication-preserving coordinate/primitive certificate is claimed. -/
theorem exists_regularMap [Module.FaithfullyFlat R S] :
    ∃ t : affine (A := k) S ⟶ AdditiveGroupScheme.object k,
      η[affine (A := k) S] ≫ t = η[AdditiveGroupScheme.object k] ∧ n ≫ t = φ ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) S) (a : X ⟶ N),
        (p*(a ≫ n)) ≫ t = (p ≫ t)*(a ≫ φ) := by
  obtain ⟨s,hs⟩ := AffineKernelCharacterDescent.exists_difference_coordinate R S n hk φ
  exact ⟨regularMap S s,regularMap_unit S s,regularMap_kernel R S n hk φ s hs,
    regularMap_action R S n hk φ s hs⟩
end LocalDensityMass.AffineKernelCharacterCoordinate
