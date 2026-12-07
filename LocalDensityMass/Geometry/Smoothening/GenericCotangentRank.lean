import LocalDensityMass.Geometry.Smoothening.OrthogonalTangentRank
import LocalDensityMass.Geometry.Smoothening.SmootheningGenericFiber
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupTranslation

/-! Transport the generic identity cotangent rank through the
naive/flat-closure/FIRST/chain comparison, with counits and coordinates.
No generic purity or special-fibre Krull dimension is inferred here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.NaiveOrthogonal
universe u
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
attribute [local instance] Over.cartesianMonoidalCategory

/-- The represented group counit is the full identity coordinate map. -/
theorem affineCounit_eq_identityCoordinateMap :
    letI := groupObject H
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H)) := groupObject H
    AffineEtaleReduction.counit (A := A) (Ring H) = identityCoordinateMap H A := by
  letI := groupObject H
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H)) := groupObject H
  apply (represented H).injective
  rw [identityCoordinateMap, represented_lift]
  have he : affinePoint H (AffineEtaleReduction.counit (A := A) (Ring H)) =
      (1 : AffineEtaleReduction.affine (A := A) A ⟶ Over.mk (projection H)) :=
    AffineEtaleReduction.affineMap_coordinates (Ring H) _
  exact (affinePointsMulEquiv_affinePoint H _).symm.trans
    ((congrArg (affinePointsMulEquiv H A) he).trans (map_one _))

/-- Cancel the augmentation tensor, retaining the K-valued
identity counit rather than changing the coordinate-ring action. -/
def identityCotangentScalarEquiv :
    letI := identityPointAlgebra H K
    K ⊗[A] AffineEtaleReduction.IdentityDifferential.Module (Ring H)
      (identityCoordinateMap H A) ≃ₗ[K] K ⊗[Ring H] Ω[Ring H⁄A] := by
  letI := identityPointAlgebra H K
  letI : Algebra (Ring H) A := identityPointAlgebra H A
  letI : IsScalarTower (Ring H) A K := IsScalarTower.of_algebraMap_eq fun r =>
    (AlgHom.congr_fun (identityCoordinateMap_natural H (Algebra.ofId A K)) r).symm
  change K ⊗[A] (A ⊗[Ring H] Ω[Ring H⁄A]) ≃ₗ[K] K ⊗[Ring H] Ω[Ring H⁄A]
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange (Ring H) A K K Ω[Ring H⁄A]

/-- Every integral coordinate keeps its generic differential. -/
theorem identityCotangentScalarEquiv_d (r : Ring H) (a : K) :
    letI := identityPointAlgebra H K
    identityCotangentScalarEquiv H
      (a ⊗ₜ[A] AffineEtaleReduction.IdentityDifferential.d (Ring H)
        (identityCoordinateMap H A) r) = a ⊗ₜ[Ring H] KaehlerDifferential.D A (Ring H) r := by
  letI := identityPointAlgebra H K
  letI : Algebra (Ring H) A := identityPointAlgebra H A
  letI : IsScalarTower (Ring H) A K := IsScalarTower.of_algebraMap_eq fun r =>
    (AlgHom.congr_fun (identityCoordinateMap_natural H (Algebra.ofId A K)) r).symm
  change TensorProduct.AlgebraTensorModule.cancelBaseChange (Ring H) A K K Ω[Ring H⁄A]
    (a ⊗ₜ[A] ((1 : A) ⊗ₜ[Ring H] KaehlerDifferential.D A (Ring H) r)) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)] [GrpObj (affine (A := A) S)]

/-- A genuine group comparison preserves the whole extracted counit. -/
theorem counit_comp_of_isMonHom (f : R →ₐ[A] S) [IsMonHom (affineMap f)] :
    (counit (A := A) S).comp f = counit (A := A) R := by
  apply (coordinatesEquiv R).symm.injective
  change affineMap ((counit (A := A) S).comp f) = affineMap (counit (A := A) R)
  rw [affineMap_comp]
  change affineMap (coordinates S (1 : affine (A := A) A ⟶ affine (A := A) S)) ≫
    affineMap f = affineMap (coordinates R (1 : affine (A := A) A ⟶ affine (A := A) R))
  rw [affineMap_coordinates, affineMap_coordinates]
  exact MonObj.one_comp _
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- The entire comparison preserves the naive identity. -/
theorem geometricDilatationSourceCoordinateMap_counit (m : ℕ) :
    (counit (A := A) (L.geometricDilatationStage D m).carrier).comp
      (L.geometricDilatationSourceCoordinateMap D m) =
        NaiveOrthogonal.identityCoordinateMap L.gram A := by
  letI := NaiveOrthogonal.groupObject L.gram
  letI : GrpObj (affine (A := A) (NaiveOrthogonal.Ring L.gram)) := NaiveOrthogonal.groupObject L.gram
  letI : IsMonHom (affineMap (L.geometricDilatationSourceCoordinateMap D m)) :=
    L.geometricDilatationSourceComparison_isMonHom D m
  exact (counit_comp_of_isMonHom (L.geometricDilatationSourceCoordinateMap D m)).trans
    (NaiveOrthogonal.affineCounit_eq_identityCoordinateMap L.gram)

/-- The existing generic equivalence, with its same tensor factors on the left. -/
def geometricDilatationSource_genericLeftAlgebraEquiv (m : ℕ) :
    F ⊗[A] NaiveOrthogonal.Ring L.gram ≃ₐ[F]
      F ⊗[A] (L.geometricDilatationStage D m).carrier :=
  { __ := (Algebra.TensorProduct.comm A F _).toRingEquiv.trans
      ((L.geometricDilatationSource_genericRingEquiv D m).trans
        (Algebra.TensorProduct.comm A _ F).toRingEquiv)
    commutes' := fun a => by
      change (Algebra.TensorProduct.comm A _ F)
        (L.geometricDilatationSource_genericRingEquiv D m
          ((Algebra.TensorProduct.comm A F _) (a ⊗ₜ[A] 1))) = a ⊗ₜ[A] 1
      rw [Algebra.TensorProduct.comm_tmul, geometricDilatationSource_genericRingEquiv_tmul,
        Algebra.TensorProduct.comm_tmul, map_one] }

@[simp] theorem geometricDilatationSource_genericLeftAlgebraEquiv_tmul (m : ℕ)
    (a : F) (r : NaiveOrthogonal.Ring L.gram) :
    L.geometricDilatationSource_genericLeftAlgebraEquiv D m (a ⊗ₜ[A] r) =
      a ⊗ₜ[A] L.geometricDilatationSourceCoordinateMap D m r := by
  change (Algebra.TensorProduct.comm A _ F)
    (L.geometricDilatationSource_genericRingEquiv D m
      ((Algebra.TensorProduct.comm A F _) (a ⊗ₜ[A] r))) = _
  rw [Algebra.TensorProduct.comm_tmul, geometricDilatationSource_genericRingEquiv_tmul,
    Algebra.TensorProduct.comm_tmul]

/-- Differentiation of the generic equivalence, using its counit
law. No cotangent isomorphism or coordinate square is an extra input. -/
def geometricDilatationSource_identityDifferentialTensorEquiv (m : ℕ) :
    F ⊗[A] IdentityDifferential.Module (NaiveOrthogonal.Ring L.gram)
      (NaiveOrthogonal.identityCoordinateMap L.gram A) ≃ₗ[F]
        F ⊗[A] identityDifferential (A := A) (L.geometricDilatationStage D m).carrier :=
  IdentityDifferential.tensorEquiv _ _ F _
    (L.geometricDilatationSourceCoordinateMap D m)
    (L.geometricDilatationSourceCoordinateMap_counit D m)
    (L.geometricDilatationSource_genericLeftAlgebraEquiv D m)
    (L.geometricDilatationSource_genericLeftAlgebraEquiv_tmul D m)

/-- Every coordinate differential is carried to its image. -/
theorem geometricDilatationSource_identityDifferentialTensorEquiv_d (m : ℕ)
    (a : F) (r : NaiveOrthogonal.Ring L.gram) :
    L.geometricDilatationSource_identityDifferentialTensorEquiv D m
      (a ⊗ₜ[A] IdentityDifferential.d (NaiveOrthogonal.Ring L.gram)
        (NaiveOrthogonal.identityCoordinateMap L.gram A) r) =
      a ⊗ₜ[A] IdentityDifferential.d (L.geometricDilatationStage D m).carrier
        (counit (A := A) (L.geometricDilatationStage D m).carrier)
        (L.geometricDilatationSourceCoordinateMap D m r) := by
  change (IdentityDifferential.map _ _ _ _ _).baseChange F _ = _
  rw [LinearMap.baseChange_tmul, IdentityDifferential.map_d]

/-- Numerical generic identity rank of every stage, obtained through
the coordinate comparison. This asserts no special-fibre dimension. -/
theorem geometricDilatationSource_genericIdentityDifferential_finrank (m : ℕ) :
    Module.finrank F (F ⊗[A] identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier) = n * (n - 1) / 2 := by
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let e := L.geometricDilatationSource_identityDifferentialTensorEquiv D m
  letI := NaiveOrthogonal.identityPointAlgebra L.gram F
  exact e.finrank_eq.symm.trans
    ((NaiveOrthogonal.identityCotangentScalarEquiv L.gram (K := F)).finrank_eq.trans
      L.genericIdentityCotangent_finrank)

/-- The F-relative Kähler identity fibre of the same generic tensor
algebra, using its extended counit. -/
theorem geometricDilatationSource_genericCotangent_finrank (m : ℕ) :
    Module.finrank F (IdentityDifferential.Module
      (F ⊗[A] (L.geometricDilatationStage D m).carrier)
      (IdentityDifferential.tensorCounit (L.geometricDilatationStage D m).carrier
        (counit (A := A) (L.geometricDilatationStage D m).carrier) F)) =
      n * (n - 1) / 2 :=
  (IdentityDifferential.tensorIdentityEquiv F (L.geometricDilatationStage D m).carrier
    (counit (A := A) (L.geometricDilatationStage D m).carrier)).finrank_eq.trans
      (L.geometricDilatationSource_genericIdentityDifferential_finrank D m)

variable {E : Type u} [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]

/-- Every further field has the same numerical identity rank. No degree or
closedness hypothesis is placed on the receiving field. -/
theorem geometricDilatationSource_fieldIdentityDifferential_finrank (m : ℕ) :
    Module.finrank E (E ⊗[A] identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier) = n * (n - 1) / 2 := by
  let M := identityDifferential (A := A) (L.geometricDilatationStage D m).carrier
  have h : Module.finrank E (E ⊗[A] M) = Module.finrank F (F ⊗[A] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A F E E M).finrank_eq.symm.trans
      (Module.finrank_baseChange (R := E) (S := F) (M' := F ⊗[A] M))
  exact h.trans (L.geometricDilatationSource_genericIdentityDifferential_finrank D m)

/-- Source-group translation identifies every generic field point
cotangent, retaining the evaluation and all translated coordinates. -/
theorem geometricDilatationSource_genericPointCotangent_finrank (m : ℕ)
    (x : affine (A := A) E ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    Module.finrank E (IdentityDifferential.Module
      (E ⊗[A] (L.geometricDilatationStage D m).carrier)
      (pointEvaluation (L.geometricDilatationStage D m).carrier x)) =
      n * (n - 1) / 2 :=
  (pointIdentityEquiv (L.geometricDilatationStage D m).carrier x).finrank_eq.trans
    (L.geometricDilatationSource_fieldIdentityDifferential_finrank D (E := E) m)
end LocalDensityMass.BasedLattice
