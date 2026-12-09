import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ReducedAffineGroupBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReducedFieldBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReductionTopology
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType

/-! Affine group reduction over a finite field: nilradical
quotient, closed group inclusion and all reduced-test points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.AffineGroupReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] [GrpObj E]

def groupObject : GrpObj (object E) := by
  letI := AffineFieldFlat.coordinateGroup E
  exact ReducedAffineGroup.groupObject (k := k) (NaiveOrthogonal.globalRing E)

/-- Both whole inclusion group diagrams use reduced tensor multiplication. -/
theorem inclusion_isMonHom :
    letI := groupObject E
    IsMonHom (inclusion E) := by
  letI := AffineFieldFlat.coordinateGroup E
  letI := groupObject E
  letI : IsMonHom (ReducedAffineGroup.inclusion (k := k) (NaiveOrthogonal.globalRing E)) :=
    ReducedAffineGroup.inclusion_isMonHom (k := k) _
  letI : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (ComponentAffine.globalIso E).inv := CategoryTheory.instIsMonHomInvOfHom _
  change IsMonHom (ReducedAffineGroup.inclusion (k := k) (NaiveOrthogonal.globalRing E) ≫
    (ComponentAffine.globalIso E).inv)
  exact CategoryTheory.instIsMonHomComp
    (ReducedAffineGroup.inclusion (k := k) (NaiveOrthogonal.globalRing E))
    (ComponentAffine.globalIso E).inv

omit [Fintype k] [GrpObj E] in
/-- Whole inclusion is injective on every scheme test. -/
theorem inclusion_mono : Mono (inclusion E) := by
  letI := inclusion_closed E
  letI : Mono (inclusion E).left := inferInstance
  exact Over.mono_of_mono_left _

def pointHom (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := groupObject E
    (X ⟶ object E) →* (X ⟶ E) := by
  letI := groupObject E
  letI := inclusion_isMonHom E
  exact { toFun p := p ≫ inclusion E
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }

/-- Every reduced global-section test factors uniquely through the reduction. No affine/finite-type/field restriction on the test scheme. -/
theorem pointHom_bijective (X : Over (NaiveOrthogonal.Base (A := k)))
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)] : Function.Bijective (pointHom E X) := by
  letI := groupObject E
  letI := inclusion_mono E
  constructor
  · intro p q hpq
    exact (cancel_mono (inclusion E)).mp hpq
  · intro p
    let R := NaiveOrthogonal.globalRing E
    let z : R →ₐ[k] NaiveOrthogonal.globalRing X :=
      NaiveOrthogonal.affineOverHomEquiv R X (p ≫ (ComponentAffine.globalIso E).hom)
    let q := (NaiveOrthogonal.affineOverHomEquiv (Ring E) X).symm (ReducedCoordinates.factor z)
    refine ⟨q,?_⟩
    change q ≫ inclusion E = p
    rw [inclusion]
    apply (cancel_mono (ComponentAffine.globalIso E).hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
    rw [ComponentAffine.coordinates_spec_comp]
    change (NaiveOrthogonal.affineOverHomEquiv (Ring E) X q).comp (Ideal.Quotient.mkₐ k _) = z
    rw [Equiv.apply_symm_apply,ReducedCoordinates.factor_comp]

/-- True reduced-test group equivalence, with literal full inclusion values. -/
def pointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k)))
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)] :
    letI := groupObject E
    (X ⟶ object E) ≃* (X ⟶ E) := by
  letI := groupObject E
  exact MulEquiv.ofBijective (pointHom E X) (pointHom_bijective E X)

@[simp] theorem pointsMulEquiv_apply (X : Over (NaiveOrthogonal.Base (A := k)))
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)] (p : X ⟶ object E) :
    pointsMulEquiv E X p = p ≫ inclusion E := rfl

omit [Fintype k] [IsAffine E.left] [GrpObj E] in
/-- The nilradical quotient gives reducedness. -/
theorem reduced : IsReduced (object E).left := by
  letI : _root_.IsReduced (Ring E) := ReducedAffineGroup.ringReduced _
  exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (Ring E))))

omit [Fintype k] [GrpObj E] in
/-- Finite-type geometry of the same reduced group. -/
theorem geometry [LocallyOfFiniteType E.hom] :
    IsAffine (object E).left ∧ LocallyOfFiniteType (object E).hom ∧ IsReduced (object E).left := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing E) := ComponentAffine.globalFiniteType E
  letI : Algebra.FiniteType k (Ring E) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hf : LocallyOfFiniteType (object E).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact ⟨inferInstanceAs (IsAffine (Spec (CommRingCat.of (Ring E)))),hf,reduced E⟩

omit [IsAffine E.left] [GrpObj E] in
/-- Every field fibre of this literal reduction is reduced, without restrictions
on field size, degree or closedness. -/
theorem field_reduced (K : Type u) [Field K] [Algebra k K] :
    IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj (object E)).left := by
  letI : IsAffine (object E).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (Ring E))))
  letI := reduced E
  exact AffineReducedField.field_reduced (object E) K

end LocalDensityMass.AffineGroupReduction
