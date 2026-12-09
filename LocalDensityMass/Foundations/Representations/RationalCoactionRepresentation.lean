import LocalDensityMass.Foundations.HopfAlgebras.CoactionCoefficientEvaluation
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGroupPointProductTest
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.Representations.SchemeLinearRepresentation

/-! An entire coaction with all-algebra group actions gives a rational scheme representation. Quotient actions will construct these inputs;
no representation or coaction law is postulated. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RationalCoaction
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V]

/-- Literal coefficient evaluation over ANY commutative receiving algebra. -/
def evaluate {T : Type u} [CommRing T] [Algebra k T] (p : R →ₐ[k] T) :
    V ⊗[k] R →ₗ[k] T ⊗[k] V :=
  (TensorProduct.comm k V T).toLinearMap.comp (TensorProduct.map LinearMap.id p.toLinearMap)

def operator (δ : V →ₗ[k] V ⊗[k] R) {T : Type u} [CommRing T] [Algebra k T]
    (p : R →ₐ[k] T) : Module.End T (T ⊗[k] V) :=
  ((evaluate p).comp δ).liftBaseChange T

/-- Every basis coordinate is the corresponding whole tensor contraction. -/
theorem matrix_entry {N : ℕ} (b : Basis (Fin N) k V) (δ : V →ₗ[k] V ⊗[k] R)
    {T : Type u} [CommRing T] [Algebra k T] (p : R →ₐ[k] T) (i j : Fin N) :
    LinearMap.toMatrix (b.baseChange T) (b.baseChange T) (operator δ p) i j =
      p (CoactionInvariants.coefficient (b.coord i) (δ (b j))) := by
  simp only [LinearMap.toMatrix_apply,Basis.baseChange_apply,operator,
    LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply]
  exact CoactionInvariants.evaluated_coefficient b p _ i

attribute [local instance] Over.cartesianMonoidalCategory
variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {N : ℕ} (b : Basis (Fin N) k V)
  (δ : V →ₗ[k] V ⊗[k] SchemeLinear.coordinateRing E)
  (ρ : ∀ (T : Type u) [CommRing T] [Algebra k T],
    (AffineEtaleReduction.affine (A := k) T ⟶ E) →* Module.End T (T ⊗[k] V))
  (hρ : ∀ (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E),
    ρ T p = operator δ (AffineEtaleReduction.coordinates (SchemeLinear.coordinateRing E)
      (p ≫ (ComponentAffine.globalIso E).hom)))
local instance coactionTargetGroup : GrpObj (Unitriangular.glObject k N) := NaiveOrthogonal.groupObject 0
variable (T : Type u) [CommRing T] [Algebra k T]

/-- Both inverse arrays come from the same all-algebra group action. -/
def point (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) k) T where
  matrix := LinearMap.toMatrix (b.baseChange T) (b.baseChange T) (ρ T p)
  inverse := LinearMap.toMatrix (b.baseChange T) (b.baseChange T) (ρ T p⁻¹)
  mul_inverse := by
    rw [← LinearMap.toMatrix_mul,← map_mul,mul_inv_cancel,map_one,LinearMap.toMatrix_one]
  inverse_mul := by
    rw [← LinearMap.toMatrix_mul,← map_mul,inv_mul_cancel,map_one,LinearMap.toMatrix_one]
  gram_eq := by simp

def pointHom : (AffineEtaleReduction.affine (A := k) T ⟶ E) →*
    NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) k) T where
  toFun := point E b ρ T
  map_one' := by
    apply NaiveOrthogonal.Point.ext
    · change LinearMap.toMatrix _ _ (ρ T 1) = 1
      rw [map_one,LinearMap.toMatrix_one]
    · change LinearMap.toMatrix _ _ (ρ T (1 : AffineEtaleReduction.affine (A := k) T ⟶ E)⁻¹) = 1
      rw [inv_one,map_one,LinearMap.toMatrix_one]
  map_mul' p q := by
    apply NaiveOrthogonal.Point.ext
    · change LinearMap.toMatrix _ _ (ρ T (p*q)) =
        LinearMap.toMatrix _ _ (ρ T p) * LinearMap.toMatrix _ _ (ρ T q)
      rw [map_mul,LinearMap.toMatrix_mul]
    · change LinearMap.toMatrix _ _ (ρ T (p*q)⁻¹) =
        LinearMap.toMatrix _ _ (ρ T q⁻¹) * LinearMap.toMatrix _ _ (ρ T p⁻¹)
      rw [mul_inv_rev,map_mul,LinearMap.toMatrix_mul]

include hρ in
/-- Scalar naturality retains both arrays and every whole coefficient. -/
theorem point_natural {U : Type u} [CommRing U] [Algebra k U] (f : T →ₐ[k] U)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    point E b ρ U (AffineEtaleReduction.affineMap f ≫ p) = (point E b ρ T p).map 0 f := by
  have hf (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (i j : Fin N) :
      LinearMap.toMatrix (b.baseChange U) (b.baseChange U)
        (ρ U (AffineEtaleReduction.affineMap f ≫ p)) i j =
      f (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) (ρ T p) i j) := by
    rw [hρ,hρ,matrix_entry,matrix_entry]
    have hc := AffineEtaleReduction.coordinates_comp (SchemeLinear.coordinateRing E) f
      (p ≫ (ComponentAffine.globalIso E).hom)
    exact AlgHom.congr_fun hc _
  apply NaiveOrthogonal.Point.ext
  · ext i j; exact hf p i j
  · change LinearMap.toMatrix _ _ (ρ U (AffineEtaleReduction.affineMap f ≫ p)⁻¹) = _
    rw [← GrpObj.comp_inv]
    ext i j; exact hf p⁻¹ i j

/-- The universal point constructs the full GL coordinate map. -/
def coordinates : NaiveOrthogonal.Ring (0 : Matrix (Fin N) (Fin N) k) →ₐ[k]
    SchemeLinear.coordinateRing E :=
  NaiveOrthogonal.lift 0 (point E b ρ _ (SchemeLinear.universalPoint E))

include hρ in
theorem coordinates_natural (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    (AffineEtaleReduction.coordinates (SchemeLinear.coordinateRing E)
      (p ≫ (ComponentAffine.globalIso E).hom)).comp (coordinates E b ρ) =
      NaiveOrthogonal.lift 0 (point E b ρ T p) := by
  rw [coordinates,NaiveOrthogonal.lift_natural,← point_natural E b δ ρ hρ]
  rw [SchemeLinear.point_universal]

def morphism : E ⟶ Unitriangular.glObject k N :=
  (ComponentAffine.globalIso E).hom ≫ AffineEtaleReduction.affineMap (coordinates E b ρ)

include hρ in
theorem morphism_points (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ morphism E b ρ) = point E b ρ T p := by
  have h : p ≫ morphism E b ρ = NaiveOrthogonal.affinePoint 0
      (NaiveOrthogonal.lift 0 (point E b ρ T p)) := by
    rw [← coordinates_natural E b δ ρ hρ]
    change p ≫ ((ComponentAffine.globalIso E).hom ≫ _) = AffineEtaleReduction.affineMap _
    rw [← Category.assoc,AffineEtaleReduction.affineMap_comp,
      AffineEtaleReduction.affineMap_coordinates]
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) h).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0
      (NaiveOrthogonal.lift 0 (point E b ρ T p))).trans
      (NaiveOrthogonal.represented_lift 0 (point E b ρ T p)))

include hρ in
/-- The universal tensor pair reflects all-algebra products to the
categorical group diagrams of this same constructed map. -/
theorem morphism_isMonHom : IsMonHom (morphism E b ρ) := by
  let R := SchemeLinear.coordinateRing E
  letI := AffineFieldFlat.coordinateGroup E
  letI : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (ComponentAffine.globalIso E).inv := CategoryTheory.instIsMonHomInvOfHom _
  have hc : IsMonHom ((ComponentAffine.globalIso E).inv ≫ morphism E b ρ) := by
    apply AffineGroupTest.isMonHom_of_point_products R
    intro T _ _ p q
    simp only [← Category.assoc,MonObj.mul_comp]
    apply (NaiveOrthogonal.affinePointsMulEquiv 0 T).injective
    let p' := p ≫ (ComponentAffine.globalIso E).inv
    let q' := q ≫ (ComponentAffine.globalIso E).inv
    exact (morphism_points E b δ ρ hρ T (p'*q')).trans
      (((pointHom E b ρ T).map_mul p' q').trans
        ((congrArg₂ (fun x y => x*y)
          (morphism_points E b δ ρ hρ T p').symm
          (morphism_points E b δ ρ hρ T q').symm).trans
          ((NaiveOrthogonal.affinePointsMulEquiv 0 T).map_mul
            (p' ≫ morphism E b ρ) (q' ≫ morphism E b ρ)).symm))
  letI := hc
  have he : morphism E b ρ = (ComponentAffine.globalIso E).hom ≫
      ((ComponentAffine.globalIso E).inv ≫ morphism E b ρ) := by simp
  rw [he]
  exact CategoryTheory.instIsMonHomComp _ _

/-- A rational representation, built from ordinary whole coaction and
all-algebra group actions. It receives no representation certificate. -/
def representation : SchemeLinear.Representation E b :=
  ⟨morphism E b ρ,morphism_isMonHom E b δ ρ hρ⟩

/-- The constructed representation has EXACTLY the input all-algebra operators. -/
theorem representation_operators (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    SchemeLinear.operators E b (representation E b δ ρ hρ) T p = ρ T p := by
  apply (LinearMap.toMatrix (b.baseChange T) (b.baseChange T)).injective
  rw [SchemeLinear.operators_toLin,LinearMap.toMatrix_toLin]
  exact congrArg NaiveOrthogonal.Point.matrix (morphism_points E b δ ρ hρ T p)

/-- Its whole universal coaction is the input coaction, before any field test. -/
theorem representation_coaction : SchemeLinear.coaction E b (representation E b δ ρ hρ) = δ := by
  ext v
  change (TensorProduct.comm k (SchemeLinear.coordinateRing E) V)
    (SchemeLinear.operators E b (representation E b δ ρ hρ) _ (SchemeLinear.universalPoint E)
      (1 ⊗ₜ[k] v)) = δ v
  rw [representation_operators E b δ ρ hρ,hρ]
  have hc : AffineEtaleReduction.coordinates (SchemeLinear.coordinateRing E)
      (SchemeLinear.universalPoint E ≫ (ComponentAffine.globalIso E).hom) = AlgHom.id k _ := by
    rw [SchemeLinear.universalPoint,Iso.inv_hom_id]
    exact AffineGroupCoalgebra.coordinates_id _
  rw [hc]
  simp only [operator,evaluate,LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply,
    AlgHom.toLinearMap_id,TensorProduct.map_id,LinearMap.id_apply]
  exact (TensorProduct.comm k V (SchemeLinear.coordinateRing E)).symm_apply_apply (δ v)
end LocalDensityMass.RationalCoaction
