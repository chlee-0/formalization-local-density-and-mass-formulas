import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineSchemeCoordinates

/-! Gamma-Spec group representation from proved whole algebra laws.
The source invariant application constructs all operation laws internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineHopfRepresentation
universe u
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  (δ : R →ₐ[k] R ⊗[k] R) (ε : R →ₐ[k] k) (S : R →ₐ[k] R)
  (hL : (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := R) ε) (AlgHom.id k R)).comp δ = AlgHom.id k R)
  (hR : (Algebra.TensorProduct.productMap (AlgHom.id k R) (ComponentAlgebra.pointOne (T := R) ε)).comp δ = AlgHom.id k R)
  (hS : (Algebra.TensorProduct.productMap S (AlgHom.id k R)).comp δ = ComponentAlgebra.pointOne (T := R) ε)
  (hδ : (Algebra.TensorProduct.map δ (AlgHom.id k R)).comp δ =
    (Algebra.TensorProduct.assoc k k k R R R).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k R) δ).comp δ))
attribute [local instance] Over.cartesianMonoidalCategory
include hL hR hS hδ
/-- Point groups over every receiving algebra, zero and nonreduced included. -/
def algebraPointGroup (T : Type u) [CommRing T] [Algebra k T] : Group (R →ₐ[k] T) :=
  ComponentAlgebra.groupStructure δ ε S hL hR hS hδ

def algebraPointsMap {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (φ : T →ₐ[k] U) :
    letI := algebraPointGroup R δ ε S hL hR hS hδ T
    letI := algebraPointGroup R δ ε S hL hR hS hδ U
    (R →ₐ[k] T) →* (R →ₐ[k] U) := by
  letI := algebraPointGroup R δ ε S hL hR hS hδ T
  letI := algebraPointGroup R δ ε S hL hR hS hδ U
  exact {
    toFun f := φ.comp f
    map_one' := ComponentAlgebra.pointOne_postcompose ε φ
    map_mul' f g := ComponentAlgebra.pointMul_postcompose δ φ f g }

/-- Group-valued presheaf on all base-field schemes. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := by
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing X.unop)
    exact GrpCat.of (R →ₐ[k] NaiveOrthogonal.globalRing X.unop)
  map {X Y} f := by
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing X.unop)
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing Y.unop)
    exact GrpCat.ofHom (algebraPointsMap R δ ε S hL hR hS hδ (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing X.unop)
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply AlgHom.ext
    intro b
    simp [algebraPointsMap, NaiveOrthogonal.globalPullback]
  map_comp {X Y Z} f g := by
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing X.unop)
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing Y.unop)
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing Z.unop)
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro h
    apply AlgHom.ext
    intro b
    simp [algebraPointsMap, NaiveOrthogonal.globalPullback]
    rfl

/-- The same Spec(B) represents the presheaf without test restrictions. -/
def schemeRepresented : (pointPresheaf R δ ε S hL hR hS hδ ⋙ forget GrpCat).RepresentableBy (AffineEtaleReduction.affine (A := k) R) where
  homEquiv {X} := NaiveOrthogonal.affineOverHomEquiv R X
  homEquiv_comp f g := by
    change NaiveOrthogonal.affineOverHomEquiv R _ (f ≫ g) =
      (NaiveOrthogonal.globalPullback f).comp (NaiveOrthogonal.affineOverHomEquiv R _ g)
    exact NaiveOrthogonal.affineOverHomEquiv_comp R f g

/-- Represented group, from proved whole Hopf equations. -/
def group : GrpObj (AffineEtaleReduction.affine (A := k) R) := GrpObj.ofRepresentableBy _ (pointPresheaf R δ ε S hL hR hS hδ) (schemeRepresented R δ ε S hL hR hS hδ)

/-- ALL scheme point groups retain the literal coordinate operations. -/
def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := group R δ ε S hL hR hS hδ
    letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing X)
    (X ⟶ AffineEtaleReduction.affine (A := k) R) ≃* (R →ₐ[k] NaiveOrthogonal.globalRing X) := by
  letI := group R δ ε S hL hR hS hδ
  letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing X)
  exact {
    toEquiv := (schemeRepresented R δ ε S hL hR hS hδ).homEquiv
    map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf R δ ε S hL hR hS hδ)
      (schemeRepresented R δ ε S hL hR hS hδ)).hom.app (op X)).hom.map_mul }

theorem group_multiplication_tensor :
    letI := group R δ ε S hL hR hS hδ
    ComponentAffine.tensorComparison R ≫ μ[AffineEtaleReduction.affine (A := k) R] =
      AffineEtaleReduction.affineMap δ := by
  letI := group R δ ε S hL hR hS hδ
  letI : GrpObj (AffineEtaleReduction.affine (A := k) R) := group R δ ε S hL hR hS hδ
  letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing
    (AffineEtaleReduction.affine (A := k) (R ⊗[k] R)))
  apply ComponentAffine.multiplication_tensor R δ
  intro f g
  exact (schemePointsMulEquiv R δ ε S hL hR hS hδ (AffineEtaleReduction.affine (A := k) (R ⊗[k] R))).map_mul' f g

omit hL hR hS hδ in
/-- Categorical terminal unit map, retaining epsilon. -/
def unitOver : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ AffineEtaleReduction.affine (A := k) R :=
  Over.homMk (Spec.map (CommRingCat.ofHom ε.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = 𝟙 _
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (ε.comp (Algebra.ofId k R)).toRingHom) = 𝟙 _
    have he : ε.comp (Algebra.ofId k R) = AlgHom.id k k := by ext
    rw [he]
    exact Spec.map_id _)

theorem group_unit :
    letI := group R δ ε S hL hR hS hδ
    (η[AffineEtaleReduction.affine (A := k) R]).left = Spec.map (CommRingCat.ofHom ε.toRingHom) := by
  letI := group R δ ε S hL hR hS hδ
  letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))))
  have he : η[AffineEtaleReduction.affine (A := k) R] = unitOver R ε := by
    apply (schemeRepresented R δ ε S hL hR hS hδ).homEquiv.injective
    change (schemeRepresented R δ ε S hL hR hS hδ).homEquiv ((schemeRepresented R δ ε S hL hR hS hδ).homEquiv.symm 1) = _
    rw [Equiv.apply_symm_apply]
    change ComponentAlgebra.pointOne ε =
      NaiveOrthogonal.affineOverHomEquiv R _ (unitOver R ε)
    apply AlgHom.ext
    intro b
    have hp := congrArg (fun f : CommRingCat.of R ⟶
      NaiveOrthogonal.globalRing (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) => f b)
      (NaiveOrthogonal.globalHomEquiv_spec_comp (Spec (.of k)) (.of R) (.of k) (𝟙 _)
        (CommRingCat.ofHom ε.toRingHom))
    change NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of R)
        (𝟙 _ ≫ Spec.map (CommRingCat.ofHom ε.toRingHom)) b =
      NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of k) (𝟙 _) (ε b) at hp
    change NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of k) (𝟙 _) (ε b) =
      NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of R)
        (Spec.map (CommRingCat.ofHom ε.toRingHom)) b
    exact hp.symm.trans (congrArg
      (fun f => NaiveOrthogonal.globalHomEquiv (Spec (.of k)) (.of R) f b)
      (Category.id_comp _))
  exact congrArg (fun f => f.left) he

theorem group_inverse :
    letI := group R δ ε S hL hR hS hδ
    ι[AffineEtaleReduction.affine (A := k) R] = AffineEtaleReduction.affineMap S := by
  letI := group R δ ε S hL hR hS hδ
  letI := algebraPointGroup R δ ε S hL hR hS hδ (NaiveOrthogonal.globalRing (AffineEtaleReduction.affine (A := k) R))
  apply (schemeRepresented R δ ε S hL hR hS hδ).homEquiv.injective
  change (schemeRepresented R δ ε S hL hR hS hδ).homEquiv
    ((schemeRepresented R δ ε S hL hR hS hδ).homEquiv.symm ((schemeRepresented R δ ε S hL hR hS hδ).homEquiv (𝟙 _))⁻¹) = _
  rw [Equiv.apply_symm_apply]
  change (NaiveOrthogonal.affineOverHomEquiv R _ (𝟙 _)).comp S =
    NaiveOrthogonal.affineOverHomEquiv R _ (AffineEtaleReduction.affineMap S)
  simpa only [Category.id_comp] using
    (ComponentAffine.coordinates_spec_comp R R (AffineEtaleReduction.affine (A := k) R) (𝟙 _)
      S).symm


end LocalDensityMass.AffineHopfRepresentation
