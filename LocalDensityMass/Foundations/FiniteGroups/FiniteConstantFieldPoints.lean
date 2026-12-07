import LocalDensityMass.Geometry.Components.ComponentSchemes.ConstantComponentRecoveryCore

/-! Whole base-field tests of a constant group scheme recover labels over every receiving field, with all coefficient/scalar equations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFunctionGroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k C E : Type u} [Field k] [Group C] [Fintype C] [DecidableEq C]
  [Field E] [Algebra k E]
local instance receivingFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) := schemeGroup

def evaluationAffineHom : C →* (AffineEtaleReduction.affine (A := k) k ⟶
    AffineEtaleReduction.affine (A := k) (C → k)) :=
  ( { toFun := fun p => (ComponentAffine.sameFieldTestIso (k := k)).hom ≫ p
      map_one' := MonObj.comp_one _
      map_mul' := fun p q => MonObj.comp_mul _ p q } :
    (𝟙_ _ ⟶ AffineEtaleReduction.affine (A := k) (C → k)) →*
      (AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) (C → k))).comp
    (evaluationPointEquiv (E := k) (C := C)).toMonoidHom

theorem evaluationAffineHom_value (c : C) : evaluationAffineHom (k := k) c =
    AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) c) := by
  change (ComponentAffine.sameFieldTestIso (k := k)).hom ≫
    ((ComponentAffine.sameFieldTestIso (k := k)).inv ≫ _) = _
  rw [Iso.hom_inv_id_assoc]

def evaluationFieldHom : C →* (AffineEtaleReduction.affine (A := k) E ⟶
    AffineEtaleReduction.affine (A := k) (C → k)) :=
  ( { toFun := fun p => AffineEtaleReduction.affineMap (Algebra.ofId k E) ≫ p
      map_one' := MonObj.comp_one _
      map_mul' := fun p q => MonObj.comp_mul _ p q } :
    (AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) (C → k)) →*
      (AffineEtaleReduction.affine (A := k) E ⟶ AffineEtaleReduction.affine (A := k) (C → k))).comp
    (evaluationAffineHom (k := k))

theorem evaluationFieldHom_value (c : C) : evaluationFieldHom (k := k) (E := E) c =
    AffineEtaleReduction.affineMap ((Algebra.ofId k E).comp (Pi.evalAlgHom k (fun _ => k) c)) := by
  change AffineEtaleReduction.affineMap (Algebra.ofId k E) ≫ evaluationAffineHom c = _
  rw [evaluationAffineHom_value,← AffineEtaleReduction.affineMap_comp]

theorem evaluationFieldHom_surjective : Function.Surjective (evaluationFieldHom (k := k) (C := C) (E := E)) := by
  intro p
  obtain ⟨c,hc,_⟩ := fieldPoint_exists_unique (AffineEtaleReduction.coordinates (C → k) p)
  refine ⟨c,?_⟩
  rw [evaluationFieldHom_value]
  apply (AffineEtaleReduction.coordinatesEquiv (C → k)).injective
  change AffineEtaleReduction.coordinates (C → k) (AffineEtaleReduction.affineMap _) = _
  rw [AffineEtaleReduction.coordinates_affineMap]
  apply AlgHom.ext
  intro h
  exact (hc h).symm
theorem evaluationFieldHom_injective : Function.Injective (evaluationFieldHom (k := k) (C := C) (E := E)) := by
  intro c d h
  have he := congrArg (AffineEtaleReduction.coordinates (C → k)) h
  rw [evaluationFieldHom_value,evaluationFieldHom_value,
    AffineEtaleReduction.coordinates_affineMap,AffineEtaleReduction.coordinates_affineMap] at he
  have hv := AlgHom.congr_fun he (Pi.single (M := fun _ : C => k) c 1)
  have hv' : (1:k) = Pi.single (M := fun _ : C => k) c 1 d := by
    have hs : (Algebra.ofId k E) (1 : k) = (Algebra.ofId k E) (Pi.single (M := fun _ : C => k) c 1 d) := by
      simpa only [AlgHom.comp_apply,Pi.evalAlgHom_apply,Pi.single_eq_same] using hv
    exact (Algebra.ofId k E).toRingHom.injective hs
  by_contra hcd
  simp only [Pi.single_apply,if_neg (Ne.symm hcd),one_ne_zero] at hv'
end LocalDensityMass.FiniteFunctionGroup
