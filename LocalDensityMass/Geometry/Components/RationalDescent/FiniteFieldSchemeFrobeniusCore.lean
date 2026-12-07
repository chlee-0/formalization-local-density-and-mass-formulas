import LocalDensityMass.Geometry.Components.RationalDescent.FiniteFieldCoordinateFrobeniusBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic
import LocalDensityMass.Foundations.CotangentTheory.AffineIdentityDifferential

/-! Finite-field Frobenius and Lang scheme maps. Whole operations,
scalar coefficients and every point differential are retained; Lang openness
and surjectivity are not assumed or asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFieldScheme
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] [Fintype k]
variable (R : Type u) [CommRing R] [Algebra k R]

/-- Frobenius endomorphism of same affine scheme over k. -/
def frobenius : AffineEtaleReduction.affine (A := k) R ⟶ AffineEtaleReduction.affine (A := k) R :=
  AffineEtaleReduction.affineMap (coordinateFrobenius k R)

/-- Every point retains every q-power coordinate under scheme postcomposition. -/
theorem frobenius_coordinates {T : Type u} [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ AffineEtaleReduction.affine (A := k) R) (r : R) :
    AffineEtaleReduction.coordinates R (p ≫ frobenius k R) r =
      (AffineEtaleReduction.coordinates R p r) ^ Fintype.card k := by
  rw [← AffineEtaleReduction.affineMap_coordinates R p]
  simp only [frobenius, ← AffineEtaleReduction.affineMap_comp,
    AffineEtaleReduction.coordinates_affineMap, AlgHom.comp_apply, coordinateFrobenius_apply, map_pow]

section Group
variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]

/-- Entire counit and product diagrams derive group morphism structure, without a certificate. -/
theorem frobenius_isMonHom : IsMonHom (frobenius k R) := by
  apply ComponentAffine.isMonHom_from_coordinates (coordinateFrobenius k R)
    (AffineEtaleReduction.counit (A := k) R) (AffineEtaleReduction.comultiplication (A := k) R)
    (ComponentAffine.extracted_counit) (ComponentAffine.extracted_comultiplication)
  · ext r
    change AffineEtaleReduction.counit (A := k) R (r ^ Fintype.card k) = _
    rw [map_pow, FiniteField.pow_card]
  · rw [coordinateFrobenius_natural]
    rw [coordinateFrobenius_tensor]

/-- Lang morphism of same group scheme. It is not declared a group hom. -/
def lang : AffineEtaleReduction.affine (A := k) R ⟶ AffineEtaleReduction.affine (A := k) R :=
  (𝟙 (AffineEtaleReduction.affine (A := k) R))⁻¹ * frobenius k R

/-- Every scheme test evaluates the entire Lang morphism by the group operations. -/
theorem lang_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ AffineEtaleReduction.affine (A := k) R) :
    p ≫ lang k R = p⁻¹ * (p ≫ frobenius k R) := by
  simp only [lang, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id]

/-- Rational finite-field Lang values are identity; this is NOT geometric Lang surjectivity. -/
theorem lang_rational_points (p : AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) R) :
    p ≫ lang k R = 1 := by
  have hf : p ≫ frobenius k R = p := by
    apply (AffineEtaleReduction.coordinatesEquiv R).injective
    apply AlgHom.ext
    intro r
    change AffineEtaleReduction.coordinates R (p ≫ frobenius k R) r = AffineEtaleReduction.coordinates R p r
    rw [frobenius_coordinates, FiniteField.pow_card]
  rw [lang_points, hf, inv_mul_cancel]
end Group

/-- Q vanishes in every scalar algebra of the finite field, including zero algebras. -/
theorem card_cast_zero {K : Type u} [CommRing K] [Algebra k K] : (Fintype.card k : K) = 0 := by
  have h := congrArg (algebraMap k K) (FiniteField.cast_card_eq_zero k)
  simpa only [map_natCast, map_zero] using h

section Differential
variable {K S M : Type u} [CommRing K] [Algebra k K] [CommRing S] [Algebra K S]
  [AddCommGroup M] [Module S M] [Module K M] [IsScalarTower K S M]

omit [IsScalarTower K S M] in
/-- Every derivation kills q-powers; there is no freeness, flatness or point-density premise. -/
theorem derivation_pow_card (D : Derivation K S M) (s : S) : D (s ^ Fintype.card k) = 0 := by
  rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, card_cast_zero k, zero_smul]
end Differential

/-- The universal differential kills every q-power coordinate. -/
theorem frobenius_kaehler (r : R) :
    KaehlerDifferential.D k R (coordinateFrobenius k R r) = 0 :=
  derivation_pow_card k (KaehlerDifferential.D k R) r

/-- The full cotangent map at every k-point is zero. -/
theorem frobenius_pointDifferential (ε : R →ₐ[k] k) :
    AffineEtaleReduction.IdentityDifferential.map R
      (ε.comp (coordinateFrobenius k R)) ε (coordinateFrobenius k R) rfl = 0 := by
  apply AffineEtaleReduction.IdentityDifferential.linearMap_ext
  intro r
  rw [AffineEtaleReduction.IdentityDifferential.map_d, LinearMap.zero_apply]
  letI := ε.toAlgebra
  change (1 : k) ⊗ₜ[R] KaehlerDifferential.D k R (coordinateFrobenius k R r) = 0
  rw [frobenius_kaehler, TensorProduct.tmul_zero]

section Scalar
variable (K : Type u) [CommRing K] [Algebra k K]
local instance scalarRight : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- True scalar change of Frobenius retains right field coefficients. -/
def scalarCoordinateFrobenius : R ⊗[k] K →ₐ[K] R ⊗[k] K :=
  { __ := (Algebra.TensorProduct.map (coordinateFrobenius k R) (AlgHom.id k K)).toRingHom
    commutes' a := by
      change coordinateFrobenius k R 1 ⊗ₜ[k] a = 1 ⊗ₜ[k] a
      rw [map_one] }

theorem scalarCoordinateFrobenius_tmul (r : R) (a : K) :
    scalarCoordinateFrobenius k R K (r ⊗ₜ[k] a) = (r ^ Fintype.card k) ⊗ₜ[k] a := rfl

/-- Entire scalar Frobenius has zero differential for every derivation, with constants retained. -/
theorem scalarFrobenius_derivation {M : Type u} [AddCommGroup M]
    [Module (R ⊗[k] K) M] [Module K M] [IsScalarTower K (R ⊗[k] K) M]
    (D : Derivation K (R ⊗[k] K) M) (z : R ⊗[k] K) :
    D (scalarCoordinateFrobenius k R K z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul r a =>
    have he : scalarCoordinateFrobenius k R K (r ⊗ₜ[k] a) =
        algebraMap K (R ⊗[k] K) a * (r ⊗ₜ[k] (1 : K)) ^ Fintype.card k := by
      rw [scalarCoordinateFrobenius_tmul, Algebra.TensorProduct.tmul_pow]
      rw [one_pow]
      change (r ^ Fintype.card k) ⊗ₜ[k] a =
        (1 ⊗ₜ[k] a) * ((r ^ Fintype.card k) ⊗ₜ[k] (1 : K))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [he, D.leibniz, D.map_algebraMap, derivation_pow_card k, smul_zero, smul_zero, add_zero]

/-- Every scalar coordinate is killed by the UNIVERSAL differential. -/
theorem scalarFrobenius_kaehler (z : R ⊗[k] K) :
    KaehlerDifferential.D K (R ⊗[k] K) (scalarCoordinateFrobenius k R K z) = 0 :=
  scalarFrobenius_derivation k R K (KaehlerDifferential.D K (R ⊗[k] K)) z

/-- Whole point-cotangent map vanishes at every scalar point, without requiring it fixed. -/
theorem scalarFrobenius_pointDifferential (ε : R ⊗[k] K →ₐ[K] K) :
    AffineEtaleReduction.IdentityDifferential.map (R ⊗[k] K)
      (ε.comp (scalarCoordinateFrobenius k R K)) ε (scalarCoordinateFrobenius k R K) rfl = 0 := by
  apply AffineEtaleReduction.IdentityDifferential.linearMap_ext
  intro z
  rw [AffineEtaleReduction.IdentityDifferential.map_d, LinearMap.zero_apply]
  letI := ε.toAlgebra
  change (1 : K) ⊗ₜ[R ⊗[k] K]
    KaehlerDifferential.D K (R ⊗[k] K) (scalarCoordinateFrobenius k R K z) = 0
  rw [scalarFrobenius_kaehler, TensorProduct.tmul_zero]
end Scalar
end LocalDensityMass.FiniteFieldScheme
