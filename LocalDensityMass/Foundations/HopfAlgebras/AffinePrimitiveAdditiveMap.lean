import LocalDensityMass.Geometry.Smoothening.AffineHopf
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGlobalPointsBasic
import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme

/-! Additive characters from primitive coordinates of the same affine
group. The maps go FROM the group TO Ga. No central Ga inclusion is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffinePrimitiveAdditiveMap
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
local instance primitiveGaGroup : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

def coordinateMap (r : R) : AdditiveGroupScheme.Ring k →ₐ[k] R :=
  MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => r
def map (r : R) : affine (A := k) R ⟶ AdditiveGroupScheme.object k :=
  affineMap (coordinateMap (k := k) R r)

/-- Whole Gamma coordinates preserve the same multiplication on every scheme. -/
theorem global_coordinates_mul (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) R) :
    NaiveOrthogonal.affineOverHomEquiv R X (p*q) =
      (Algebra.TensorProduct.lift (NaiveOrthogonal.affineOverHomEquiv R X p)
        (NaiveOrthogonal.affineOverHomEquiv R X q) (fun _ _ => Commute.all _ _)).comp
        (comultiplication (A := k) R) := by
  have h := coordinates_mul R (globalPointsMulEquiv R X p) (globalPointsMulEquiv R X q)
  rw [← (globalPointsMulEquiv R X).map_mul] at h
  simpa only [globalPointsMulEquiv_apply,coordinates_affineMap] using h

theorem global_coordinates_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    NaiveOrthogonal.affineOverHomEquiv R X 1 =
      (Algebra.ofId k (NaiveOrthogonal.globalRing X)).comp (counit (A := k) R) := by
  have h := congrArg (coordinates R) ((globalPointsMulEquiv R X).map_one)
  simpa only [globalPointsMulEquiv_apply,coordinates_affineMap,coordinates_one] using h

/-- On all scheme tests the displayed Ga morphism evaluates the coordinate. -/
theorem point_value (r : R) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) R) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ map (k := k) R r)).toAdd =
      (NaiveOrthogonal.affineOverHomEquiv R X p) r := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) X
    (p ≫ affineMap (coordinateMap (k := k) R r))) (AdditiveGroupScheme.coordinate k) = _
  rw [ComponentAffine.coordinates_spec_comp]
  simp [coordinateMap,AdditiveGroupScheme.coordinate]

theorem point_one (r : R) (hr : counit (A := k) R r = 0)
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    (1 : X ⟶ affine (A := k) R) ≫ map (k := k) R r = 1 := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  change (AdditiveGroupScheme.schemePointsMulEquiv k X (1 ≫ map (k := k) R r)).toAdd =
    (AdditiveGroupScheme.schemePointsMulEquiv k X 1).toAdd
  rw [point_value,AdditiveGroupScheme.schemePoints_one,global_coordinates_one]
  simp only [AlgHom.comp_apply,hr,map_zero]

theorem point_mul (r : R)
    (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ affine (A := k) R) :
    (p*q) ≫ map (k := k) R r = (p ≫ map (k := k) R r)*(q ≫ map (k := k) R r) := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  change (AdditiveGroupScheme.schemePointsMulEquiv k X ((p*q) ≫ map (k := k) R r)).toAdd =
    (AdditiveGroupScheme.schemePointsMulEquiv k X ((p ≫ map (k := k) R r)*(q ≫ map (k := k) R r))).toAdd
  rw [AdditiveGroupScheme.schemePoints_mul,point_value,point_value,point_value,global_coordinates_mul]
  simp only [AlgHom.comp_apply,hr,map_add,Algebra.TensorProduct.lift_tmul,map_one,one_mul,mul_one]
  exact add_comm _ _

/-- Both categorical hom diagrams of this polynomial-coordinate map. -/
theorem isMonHom (r : R) (hε : counit (A := k) R r = 0)
    (hδ : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1) :
    IsMonHom (map (k := k) R r) := by
  constructor
  · rw [MonObj.one_eq_one]
    exact point_one (k := k) R r hε _
  · rw [MonObj.mul_eq_mul,point_mul (k := k) R r hδ,MonObj.mul_eq_mul,
      MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

/-- The coordinate is retained by the entire Ga map. -/
theorem map_injective : Function.Injective (map (k := k) R) := by
  intro r s h
  have he := congrArg (coordinates (AdditiveGroupScheme.Ring k)) h
  change coordinates _ (affineMap (coordinateMap (k := k) R r)) =
    coordinates _ (affineMap (coordinateMap (k := k) R s)) at he
  rw [coordinates_affineMap,coordinates_affineMap] at he
  have hv := AlgHom.congr_fun he (AdditiveGroupScheme.coordinate k)
  simpa [coordinateMap,AdditiveGroupScheme.coordinate] using hv

/-- Every affine map to the polynomial line retains one coordinate. -/
theorem map_coordinate (f : affine (A := k) R ⟶ AdditiveGroupScheme.object k) :
    map (k := k) R ((coordinates (AdditiveGroupScheme.Ring k) f) (AdditiveGroupScheme.coordinate k)) = f := by
  rw [show map (k := k) R _ = affineMap (coordinateMap (k := k) R _) from rfl, ← affineMap_coordinates _ f]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i⟩
  cases i
  simp [coordinateMap,AdditiveGroupScheme.coordinate]

omit [GrpObj (affine (A := k) R)] in
/-- The Gamma-Spec inverse reflects coefficients, including in zero rings. -/
theorem coeff_injective : Function.Injective
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) R) (𝟙 _)) := by
  intro a b h
  change (NaiveOrthogonal.globalHomEquiv (Spec (CommRingCat.of R)) (CommRingCat.of R) (𝟙 _)) a =
    (NaiveOrthogonal.globalHomEquiv (Spec (CommRingCat.of R)) (CommRingCat.of R) (𝟙 _)) b at h
  rw [NaiveOrthogonal.globalHomEquiv_eq] at h
  have hh := congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of R)).hom z) h
  change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom) a =
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom) b at hh
  rw [Iso.inv_hom_id] at hh
  exact hh

omit [GrpObj (affine (A := k) R)] in
/-- Whole Gamma composition, before any universal tensor substitution. -/
theorem primitive_coordinates_affineMap {T : Type u} [CommRing T] [Algebra k T]
    (θ : R →ₐ[k] T) : NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T)
      (affineMap θ) = (NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)).comp θ := by
  simpa only [Category.id_comp] using
    ComponentAffine.coordinates_spec_comp R T (affine (A := k) T) (𝟙 _) θ

/-- The character multiplication equation on arbitrary schemes. -/
theorem coordinates_mul_of_isMonHom (r : R) [IsMonHom (map (k := k) R r)]
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ affine (A := k) R) :
    (NaiveOrthogonal.affineOverHomEquiv R X (p*q)) r =
      (NaiveOrthogonal.affineOverHomEquiv R X p) r +
      (NaiveOrthogonal.affineOverHomEquiv R X q) r := by
  have he := congrArg (fun f => (AdditiveGroupScheme.schemePointsMulEquiv k X f).toAdd)
    (MonObj.mul_comp p q (map (k := k) R r))
  rw [AdditiveGroupScheme.schemePoints_mul,point_value,point_value,point_value] at he
  exact he

/-- The group-hom equation recovers the whole primitive tensor equation. -/
theorem comul_of_isMonHom (r : R) [IsMonHom (map (k := k) R r)] :
    comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1 := by
  let T := R ⊗[k] R
  let p : affine (A := k) T ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeLeft
  let q : affine (A := k) T ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeRight
  have he := coordinates_mul_of_isMonHom (k := k) R r (affine (A := k) T) p q
  have hm : p*q = affineMap (comultiplication (A := k) R) :=
    (affineMap_coordinates R (p*q)).symm
  rw [hm] at he
  change (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T)
    (affineMap (comultiplication (A := k) R))) r =
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T)
      (affineMap Algebra.TensorProduct.includeLeft)) r +
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T)
      (affineMap Algebra.TensorProduct.includeRight)) r at he
  rw [primitive_coordinates_affineMap,primitive_coordinates_affineMap,primitive_coordinates_affineMap] at he
  let γ : T →ₐ[k] NaiveOrthogonal.globalRing (affine (A := k) T) :=
    NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)
  change γ ((comultiplication (A := k) R) r) = γ (r ⊗ₜ[k] 1) + γ (1 ⊗ₜ[k] r) at he
  apply coeff_injective (k := k) T
  change γ ((comultiplication (A := k) R) r) = γ (1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)
  rw [map_add]
  exact he.trans (add_comm _ _)

local instance primitiveOwnHopf : HopfAlgebra k R := AffineHopf.hopf (k := k) R

theorem primitive_isMonHom (r : R) (hr : Bialgebra.IsPrimitiveElem k r) :
    IsMonHom (map (k := k) R r) :=
  isMonHom (k := k) R r (AffineHopf.primitive_counit (k := k) R r hr)
    ((AffineHopf.primitive_iff (k := k) R r).mp hr)

theorem primitive_iff_isMonHom (r : R) :
    Bialgebra.IsPrimitiveElem k r ↔ IsMonHom (map (k := k) R r) := by
  constructor
  · exact primitive_isMonHom (k := k) R r
  · intro h
    letI := h
    exact (AffineHopf.primitive_iff (k := k) R r).mpr (comul_of_isMonHom (k := k) R r)

/-- True correspondence with all group morphisms TO Ga, not a Ga subgroup. -/
def charactersEquiv : {r : R // Bialgebra.IsPrimitiveElem k r} ≃
    {f : affine (A := k) R ⟶ AdditiveGroupScheme.object k // IsMonHom f} where
  toFun r := ⟨map (k := k) R r.1,primitive_isMonHom (k := k) R r.1 r.2⟩
  invFun f := ⟨(coordinates (AdditiveGroupScheme.Ring k) f.1) (AdditiveGroupScheme.coordinate k), by
    apply (primitive_iff_isMonHom (k := k) R _).mpr
    rw [map_coordinate]
    exact f.2⟩
  left_inv r := by
    apply Subtype.ext
    apply map_injective (k := k) R
    exact map_coordinate (k := k) R (map (k := k) R r.1)
  right_inv f := Subtype.ext (map_coordinate (k := k) R f.1)

end LocalDensityMass.AffinePrimitiveAdditiveMap
