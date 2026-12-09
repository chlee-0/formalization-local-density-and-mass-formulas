import LocalDensityMass.Foundations.FlatDescent.SymmetricTensorSquareRoot
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Coordinate Verschiebung for reduced commutative affine groups over a perfect
field of characteristic two. This constructs a whole ring map; its scalar law
is inverse Frobenius, so it is NOT an ordinary k-algebra endomorphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCoordinateVerschiebung
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  [IsCommMonObj (affine (A := k) R)]

/-- The entire comultiplication is symmetric, from both universal points. -/
theorem comul_symmetric (r : R) :
    TensorProduct.comm k R R (comultiplication (A := k) R r) =
      comultiplication (A := k) R r := by
  let τ := (Algebra.TensorProduct.comm k R R).toAlgHom
  let p : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R :=
    affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R)
  let q : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R :=
    affineMap (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R)
  have hp : τ.comp (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R) =
      Algebra.TensorProduct.includeRight := by ext x; simp [τ]
  have hq : τ.comp (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R) =
      Algebra.TensorProduct.includeLeft := by ext x; simp [τ]
  have hs : affineMap τ ≫ (p*q) = p*q := by
    rw [MonObj.comp_mul]
    have h1 : affineMap τ ≫ p = q := by
      dsimp [p,q]; rw [← affineMap_comp,hp]
    have h2 : affineMap τ ≫ q = p := by
      dsimp [p,q]; rw [← affineMap_comp,hq]
    rw [h1,h2,mul_comm]
  have he := congrArg (fun z => coordinates R z r) hs
  rw [coordinates_comp] at he
  exact he

/-- The pullback of the square power map, through whole comultiplication. -/
def square : R →ₐ[k] R :=
  (Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R)).comp
    (comultiplication (A := k) R)

theorem square_coordinates : square (k := k) R =
    coordinates R ((𝟙 (affine (A := k) R))^2) := by
  have h := coordinates_mul R (𝟙 (affine (A := k) R)) (𝟙 _)
  rw [AffineGroupCoalgebra.coordinates_id] at h
  have hp : Algebra.TensorProduct.lift (AlgHom.id k R) (AlgHom.id k R)
      (fun _ _ => Commute.all _ _) =
      Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R) := by
    ext x <;> simp
  simpa only [pow_two,hp,square] using h.symm

/-- Whole symmetric tensor detection produces a root, with no received V data. -/
theorem root_exists (r : R) : ∃ x : R, x^2 = square (k := k) R r :=
  SymmetricTensorSquareRoot.exists_square _ (comul_symmetric (k := k) R r)

variable [IsReduced R]

/-- Inverse-Frobenius-semilinear coordinate Verschiebung. Reducedness makes
its symmetric-diagonal root unique, so no basis or root certificate is retained. -/
def map : R →+* R where
  toFun r := Classical.choose (root_exists (k := k) R r)
  map_one' := by
    apply SymmetricTensorSquareRoot.frobenius_injective (k := k)
    change (Classical.choose (root_exists (k := k) R 1))^2 = 1^2
    rw [Classical.choose_spec (root_exists (k := k) R 1),map_one,one_pow]
  map_mul' r s := by
    apply SymmetricTensorSquareRoot.frobenius_injective (k := k)
    change (Classical.choose (root_exists (k := k) R (r*s)))^2 =
      (Classical.choose (root_exists (k := k) R r)*Classical.choose (root_exists (k := k) R s))^2
    rw [Classical.choose_spec (root_exists (k := k) R (r*s)),mul_pow,
      Classical.choose_spec (root_exists (k := k) R r),Classical.choose_spec (root_exists (k := k) R s),map_mul]
  map_zero' := by
    apply SymmetricTensorSquareRoot.frobenius_injective (k := k)
    change (Classical.choose (root_exists (k := k) R 0))^2 = 0^2
    rw [Classical.choose_spec (root_exists (k := k) R 0),map_zero,zero_pow (by decide : 2 ≠ 0)]
  map_add' r s := by
    apply SymmetricTensorSquareRoot.frobenius_injective (k := k)
    change (Classical.choose (root_exists (k := k) R (r+s)))^2 =
      SymmetricTensorSquareRoot.frobenius (k := k) (R := R) (Classical.choose (root_exists (k := k) R r)+Classical.choose (root_exists (k := k) R s))
    rw [(SymmetricTensorSquareRoot.frobenius (k := k) (R := R)).map_add]
    change (Classical.choose (root_exists (k := k) R (r+s)))^2 =
      (Classical.choose (root_exists (k := k) R r))^2+(Classical.choose (root_exists (k := k) R s))^2
    rw [Classical.choose_spec (root_exists (k := k) R (r+s)),
      Classical.choose_spec (root_exists (k := k) R r),Classical.choose_spec (root_exists (k := k) R s),map_add]

theorem map_square (r : R) : map (k := k) R r ^ 2 = square (k := k) R r :=
  Classical.choose_spec (root_exists (k := k) R r)

/-- Whole coordinate factorization corresponding to V composed with Frobenius. -/
theorem frobenius_comp : (SymmetricTensorSquareRoot.frobenius (k := k) (R := R)).comp (map (k := k) R) =
    (square (k := k) R).toRingHom := RingHom.ext (map_square (k := k) R)

/-- The scalar rule. It need not be k-linear (e.g. Over F4). -/
theorem map_scalar (c : k) : map (k := k) R (algebraMap k R c) =
    algebraMap k R ((frobeniusEquiv k 2).symm c) := by
  apply SymmetricTensorSquareRoot.frobenius_injective (k := k)
  change (map (k := k) R (algebraMap k R c))^2 =
    (algebraMap k R ((frobeniusEquiv k 2).symm c))^2
  rw [map_square,AlgHom.commutes,← map_pow,frobeniusEquiv_symm_pow_p]

theorem map_smul (c : k) (r : R) : map (k := k) R (c • r) =
    (frobeniusEquiv k 2).symm c • map (k := k) R r := by
  simp only [Algebra.smul_def,map_mul,map_scalar]

/-- Entire square=unit forces entire Verschiebung to the inverse-Frobenius
augmentation. The target is never assumed perfect. Only the source is reduced. -/
theorem map_eq_augmentation
    (h : (𝟙 (affine (A := k) R))^2 = 1) :
    map (k := k) R = (algebraMap k R).comp
      ((frobeniusEquiv k 2).symm.toRingHom.comp (counit (A := k) R).toRingHom) := by
  apply RingHom.ext
  intro r
  apply SymmetricTensorSquareRoot.frobenius_injective (k := k)
  change map (k := k) R r ^ 2 =
    (algebraMap k R ((frobeniusEquiv k 2).symm (counit (A := k) R r)))^2
  rw [map_square,square_coordinates,h,coordinates_one,← map_pow,frobeniusEquiv_symm_pow_p]
  rfl

/-- Perfect-field Frobenius twist, represented by its inverse-
Frobenius scalar structure. No tensor/base-change/group hypothesis is supplied. -/
def twist : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom ((algebraMap k R).comp
    (frobeniusEquiv k 2).symm.toRingHom)))

/-- The constructed whole ring map gives a morphism over the base field from its twist. It is not incorrectly made an ordinary k-algebra map. -/
def relativeMap : twist (k := k) R ⟶ affine (A := k) R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (map (k := k) R))) (by
    change Spec.map (CommRingCat.ofHom (map (k := k) R)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext c
    exact map_scalar (k := k) R c)

/-- Entire base-field scheme map is the unit, including all infinitesimals. -/
theorem relativeMap_eq_one (h : (𝟙 (affine (A := k) R))^2 = 1) :
    relativeMap (k := k) R = (1 : twist (k := k) R ⟶ affine (A := k) R) := by
  let g : twist (k := k) R ⟶ affine (A := k) k :=
    Over.homMk (twist (k := k) R).hom (by simp [affine])
  have hu : g ≫ (1 : affine (A := k) k ⟶ affine (A := k) R) =
      (1 : twist (k := k) R ⟶ affine (A := k) R) := MonObj.comp_one g
  rw [← hu]
  apply Over.OverMorphism.ext
  have hi := congrArg (fun x : affine (A := k) k ⟶ affine (A := k) R => x.left)
    (affineMap_coordinates R (1 : affine (A := k) k ⟶ affine (A := k) R))
  change Spec.map (CommRingCat.ofHom (map (k := k) R)) =
    (twist (k := k) R).hom ≫ (1 : affine (A := k) k ⟶ affine (A := k) R).left
  rw [← hi]
  change Spec.map (CommRingCat.ofHom (map (k := k) R)) =
    Spec.map (CommRingCat.ofHom ((algebraMap k R).comp
      (frobeniusEquiv k 2).symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (counit (A := k) R).toRingHom)
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (map_eq_augmentation (k := k) R h)

end LocalDensityMass.AffineCoordinateVerschiebung
