import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ResidueAffineGroupCoordinates

/-! # The pulled-back group comultiplication is the base change

Generic part (Mathlib only; fields `k`, `K` with `[Algebra k K]`, a commutative `k`-algebra `R`):
* `baseChangeComul δR : K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)`, the `K`-linear extension of
 `r ↦ (1 ⊗ ·) ⊗ (1 ⊗ ·) (δR r)`;
* `eq_baseChangeComul`: a `K`-algebra map out of `K ⊗[k] R` equals `baseChangeComul δR` once it
 agrees with it on `1 ⊗ r`.

Part, for the coordinate ring `R` of an affine group over `k` and the pulled-back group `ResidueAffineGroup.groupObject (A := k) (k := K) R` on `affine (K ⊗[k] R)`
(the cartesian pullback group along `Spec K → Spec k`, transported through the tensor
isomorphism):
* `residueComultiplication_includeRight`: on `1 ⊗ r` the extracted comultiplication of the
 pulled-back group is the base change of the comultiplication of `r`;
* `residueComultiplication_eq`: hence it is `baseChangeComul (comultiplication R)`.

Proof: `ResidueAffineGroup.carrier_mul` at the test algebra `(K ⊗[k] R) ⊗[K] (K ⊗[k] R)` with
the two inclusion points (whose product has coordinates the comultiplication by definition),
then `coordinates_affineMap`. No reducedness or finite type is assumed.
-/

open CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

section Generic

variable {k K R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]

/-- The base change to `K` of a comultiplication `δR` on `R`. -/
noncomputable def baseChangeComul (δR : R →ₐ[k] R ⊗[k] R) :
    K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R) :=
  Algebra.TensorProduct.lift (Algebra.ofId K ((K ⊗[k] R) ⊗[K] (K ⊗[k] R)))
    ((Algebra.TensorProduct.productMap
      (((Algebra.TensorProduct.includeLeft :
          K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight)
      (((Algebra.TensorProduct.includeRight :
          K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight)).comp δR)
    (fun _ _ => Commute.all _ _)

/-- A `K`-algebra map out of `K ⊗[k] R` is the base change of `δR` once it agrees on `1 ⊗ r`. -/
theorem eq_baseChangeComul (δR : R →ₐ[k] R ⊗[k] R)
    (δ : K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R))
    (h : (δ.restrictScalars k).comp Algebra.TensorProduct.includeRight =
      (Algebra.TensorProduct.productMap
        (((Algebra.TensorProduct.includeLeft :
            K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
          Algebra.TensorProduct.includeRight)
        (((Algebra.TensorProduct.includeRight :
            K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
          Algebra.TensorProduct.includeRight)).comp δR) :
    δ = baseChangeComul δR := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · rw [h]
    apply AlgHom.ext
    intro r
    simp [baseChangeComul]

end Generic

section CoordinateAlgebra

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) R)]
  (K : Type u) [Field K] [Algebra k K]

/-- The extracted comultiplication of the pulled-back group on
`K ⊗[k] R` restricts on `1 ⊗ r` to the base change of the comultiplication. -/
theorem residueComultiplication_includeRight :
    letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) R
    ((LocalDensityMass.AffineEtaleReduction.comultiplication (A := K) (K ⊗[k] R)).restrictScalars
        k).comp Algebra.TensorProduct.includeRight =
      (Algebra.TensorProduct.productMap
        (((Algebra.TensorProduct.includeLeft :
            K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
          Algebra.TensorProduct.includeRight)
        (((Algebra.TensorProduct.includeRight :
            K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
          Algebra.TensorProduct.includeRight)).comp
        (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) R) := by
  letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) R
  have h := LocalDensityMass.ResidueAffineGroup.carrier_mul (A := k) (k := K)
    (T := (K ⊗[k] R) ⊗[K] (K ⊗[k] R)) R
    (LocalDensityMass.AffineEtaleReduction.affineMap
      (Algebra.TensorProduct.includeLeft : K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)))
    (LocalDensityMass.AffineEtaleReduction.affineMap
      (Algebra.TensorProduct.includeRight : K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)))
  simp only [LocalDensityMass.ResidueAffineGroup.carrier,
    LocalDensityMass.AffineEtaleReduction.coordinates_affineMap] at h
  exact h

/-- The extracted comultiplication of the pulled-back group on `K ⊗[k] R` is the
base change of the comultiplication of `R`. -/
theorem residueComultiplication_eq :
    letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) R
    LocalDensityMass.AffineEtaleReduction.comultiplication (A := K) (K ⊗[k] R) =
      baseChangeComul (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) R) := by
  letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) R
  exact eq_baseChangeComul _ _ (residueComultiplication_includeRight R K)

end CoordinateAlgebra

end LocalDensityMass.Foundations.ReductiveGroups
