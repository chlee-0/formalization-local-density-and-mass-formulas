import LocalDensityMass.Foundations.Unipotence.WittTwoScheme
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic
import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! The closed additive subgroup of the whole two-coordinate Witt scheme.
Its equation is x=0. The square kernel x^2=0 is deliberately kept distinct. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.WittTwo
universe u
variable (k : Type u) [CommRing k]
attribute [local instance] Over.cartesianMonoidalCategory
local instance ownSubgroupWitt : GrpObj (object k) := groupObject k
local instance ownSubgroupGa : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

def inclusionCoordinates : Ring k →ₐ[k] AdditiveGroupScheme.Ring k :=
  MvPolynomial.aeval fun i : Index => if i.down = 0 then 0 else AdditiveGroupScheme.coordinate k

def inclusion : AdditiveGroupScheme.object k ⟶ object k :=
  AffineEtaleReduction.affineMap (inclusionCoordinates k)

def projectionCoordinates : AdditiveGroupScheme.Ring k →ₐ[k] Ring k :=
  MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => coordinate k 0

def projection : object k ⟶ AdditiveGroupScheme.object k :=
  AffineEtaleReduction.affineMap (projectionCoordinates k)

theorem inclusion_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ AdditiveGroupScheme.object k) :
    schemePointsMulEquiv k X (p ≫ inclusion k) =
      ⟨0,(AdditiveGroupScheme.schemePointsMulEquiv k X p).toAdd⟩ := by
  change represented (NaiveOrthogonal.affineOverHomEquiv (Ring k) X
    (p ≫ AffineEtaleReduction.affineMap (inclusionCoordinates k))) = _
  rw [ComponentAffine.coordinates_spec_comp]
  ext <;> simp [represented,inclusionCoordinates,coordinate,
    AdditiveGroupScheme.schemePointsMulEquiv,AdditiveGroupScheme.schemeRepresented,
    AdditiveGroupScheme.represented] <;> rfl

theorem projection_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ object k) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ projection k)).toAdd =
      (schemePointsMulEquiv k X p).first := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) X
    (p ≫ AffineEtaleReduction.affineMap (projectionCoordinates k)))
      (AdditiveGroupScheme.coordinate k) = _
  rw [ComponentAffine.coordinates_spec_comp]
  simp [projectionCoordinates,AdditiveGroupScheme.coordinate,schemePointsMulEquiv,
    schemeRepresented,represented]
  rfl

theorem inclusion_isMonHom : IsMonHom (inclusion k) := by
  have h1 (X) : (1 : X ⟶ AdditiveGroupScheme.object k) ≫ inclusion k = 1 := by
    apply (schemePointsMulEquiv k X).injective
    rw [inclusion_points,AdditiveGroupScheme.schemePoints_one,map_one]
    rfl
  have hmul (X) (p q : X ⟶ AdditiveGroupScheme.object k) :
      (p*q) ≫ inclusion k = (p ≫ inclusion k)*(q ≫ inclusion k) := by
    apply (schemePointsMulEquiv k X).injective
    rw [map_mul,inclusion_points,inclusion_points,inclusion_points,AdditiveGroupScheme.schemePoints_mul]
    ext <;> simp
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]; exact h1 _
  · rw [MonObj.mul_eq_mul,hmul,MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

theorem projection_isMonHom : IsMonHom (projection k) := by
  have h1 (X) : (1 : X ⟶ object k) ≫ projection k = 1 := by
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    rw [projection_points,map_one,AdditiveGroupScheme.schemePoints_one]
    rfl
  have hmul (X) (p q : X ⟶ object k) :
      (p*q) ≫ projection k = (p ≫ projection k)*(q ≫ projection k) := by
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    rw [AdditiveGroupScheme.schemePoints_mul,projection_points,projection_points,projection_points,map_mul]
    rfl
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]; exact h1 _
  · rw [MonObj.mul_eq_mul,hmul,MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

/-- Whole coordinate surjectivity makes the additive inclusion closed. -/
theorem inclusion_closed : IsClosedImmersion (inclusion k).left := by
  have hs : Function.Surjective (inclusionCoordinates k) := by
    let back : AdditiveGroupScheme.Ring k →ₐ[k] Ring k :=
      MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => coordinate k 1
    have he : (inclusionCoordinates k).comp back = AlgHom.id k _ := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i⟩
      cases i
      simp [back,inclusionCoordinates,coordinate,AdditiveGroupScheme.coordinate]
    intro r
    exact ⟨back r,AlgHom.congr_fun he r⟩
  exact IsClosedImmersion.spec_of_surjective _ hs
local instance ownInclusionClosed : IsClosedImmersion (inclusion k).left := inclusion_closed k
local instance ownInclusionHom : IsMonHom (inclusion k) := inclusion_isMonHom k
local instance ownInclusionMono : Mono (inclusion k) := Over.mono_of_mono_left _

/-- Base-field Ga lift using the whole second global coordinate. -/
def lift (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object k) :
    X ⟶ AdditiveGroupScheme.object k :=
  (AdditiveGroupScheme.schemePointsMulEquiv k X).symm
    (Multiplicative.ofAdd (schemePointsMulEquiv k X p).second)

theorem lift_points (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object k) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (lift k X p)).toAdd =
      (schemePointsMulEquiv k X p).second := by
  exact congrArg Multiplicative.toAdd ((AdditiveGroupScheme.schemePointsMulEquiv k X).apply_symm_apply _)

/-- Inclusion triangle on every scheme,iff the entire first coordinate vanishes. -/
theorem lift_triangle_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object k) :
    lift k X p ≫ inclusion k = p ↔ (schemePointsMulEquiv k X p).first = 0 := by
  constructor
  · intro h
    have hh := congrArg (fun f => (schemePointsMulEquiv k X f).first) h
    rw [inclusion_points] at hh
    exact hh.symm
  · intro h
    apply (schemePointsMulEquiv k X).injective
    rw [inclusion_points,lift_points]
    ext
    · exact h.symm
    · rfl

theorem lift_unique (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object k)
    (h : (schemePointsMulEquiv k X p).first = 0)
    (g : X ⟶ AdditiveGroupScheme.object k) (hg : g ≫ inclusion k = p) : g = lift k X p := by
  apply (cancel_mono (inclusion k)).mp
  rw [hg,(lift_triangle_iff k X p).mpr h]

/-- Only source Gamma reducedness cancels the whole square-coordinate nilpotent.
Receiving schemes/rings retain all infinitesimals in the preceding laws. -/
theorem first_zero_of_square [CharP k 2]
    (X : Over (NaiveOrthogonal.Base (A := k)))
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p : X ⟶ object k) (hp : p^2 = 1) : (schemePointsMulEquiv k X p).first = 0 := by
  have he := congrArg (fun q => (schemePointsMulEquiv k X q).second) hp
  rw [schemePoints_square,map_one] at he
  exact _root_.IsReduced.eq_zero _ ⟨2,he⟩

/-- Both group diagrams of the unique lift,reflected through closed inclusion. -/
theorem lift_isMonHom (X : Over (NaiveOrthogonal.Base (A := k))) [GrpObj X]
    (p : X ⟶ object k) [IsMonHom p] (h : (schemePointsMulEquiv k X p).first = 0) :
    IsMonHom (lift k X p) := by
  have ht := (lift_triangle_iff k X p).mpr h
  have h1 (Y) : (1 : Y ⟶ X) ≫ lift k X p = 1 := by
    apply (cancel_mono (inclusion k)).mp
    rw [Category.assoc,ht,MonObj.one_comp,MonObj.one_comp]
  have hm (Y) (a b : Y ⟶ X) :
      (a*b) ≫ lift k X p = (a ≫ lift k X p)*(b ≫ lift k X p) := by
    apply (cancel_mono (inclusion k)).mp
    rw [Category.assoc,ht,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,ht,Category.assoc,ht]
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]; exact h1 _
  · rw [MonObj.mul_eq_mul,hm,MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

end LocalDensityMass.WittTwo
