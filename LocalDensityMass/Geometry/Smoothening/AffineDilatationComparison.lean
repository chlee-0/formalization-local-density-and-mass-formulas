import LocalDensityMass.Geometry.Smoothening.AffineCenterDilatation
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGlobalPointsBasic

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace LocalDensityMass.AffineEtaleReduction.Dilatation
open NaiveOrthogonal NaiveOrthogonal.FlatGroup
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A]
variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A))
open CartesianMonoidalCategory MonoidalCategory Limits

/-- Literal comparison into the supplied affine group, which need not be flat. -/
def comparisonOver : Over.mk (projection (A := A) R F k K π) ⟶ affine (A := A) R :=
  affineMap (AffineDilatation.comparison A F R π (generators (A := A) R k K))

/-- Flat tests give comparison homomorphisms into the given point groups. -/
def comparisonPointsHom (hπ : π ≠ 0) (X : LiftableReduction.DilatationGroup.FlatTest (A := A)) :
    letI := groupObject (A := A) R F k K hk π hker hπ
    (X.obj ⟶ Over.mk (projection (A := A) R F k K π)) →*
      (X.obj ⟶ affine (A := A) R) := by
  letI := groupObject (A := A) R F k K hk π hker hπ
  exact (globalPointsMulEquiv R X.obj).symm.toMonoidHom.comp
    ((conditionPoints (A := A) R k K hk π hker (globalRing X.obj)).subtype.comp
      (pointsMulEquiv (A := A) R F k K hk π hker hπ X).toMonoidHom)

/-- These homomorphisms are postcomposition by the same coordinate comparison. -/
@[simp] theorem comparisonPointsHom_eq (hπ : π ≠ 0)
    (X : LiftableReduction.DilatationGroup.FlatTest (A := A))
    (g : X.obj ⟶ Over.mk (projection (A := A) R F k K π)) :
    comparisonPointsHom (A := A) R F k K hk π hker hπ X g =
      g ≫ comparisonOver (A := A) R F k K π := by
  letI := groupObject (A := A) R F k K hk π hker hπ
  apply (globalPointsMulEquiv R X.obj).injective
  change (globalPointsMulEquiv R X.obj)
    ((globalPointsMulEquiv R X.obj).symm
      ((pointsMulEquiv (A := A) R F k K hk π hker hπ X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  apply (coordinatesEquiv R).injective
  change coordinates R (affineMap _) = coordinates R (affineMap _)
  rw [coordinates_affineMap, coordinates_affineMap]
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.obj.left (CommRingCat.of (Ring (A := A) R F k K π)) g.left).hom
      (AffineDilatation.comparison A F R π (generators (A := A) R k K) r) =
    (globalHomEquiv X.obj.left (CommRingCat.of R)
      (g.left ≫ (comparisonOver (A := A) R F k K π).left)).hom r
  exact (congrArg (fun f : CommRingCat.of R ⟶ globalRing X.obj => f r)
    (globalHomEquiv_spec_comp X.obj.left (CommRingCat.of R)
      (CommRingCat.of (Ring (A := A) R F k K π)) g.left
      (CommRingCat.ofHom
        (AffineDilatation.comparison A F R π (generators (A := A) R k K)).toRingHom))).symm

/-- Unit and product flat tests prove the comparison group diagrams. -/
theorem comparison_isMonHom (hπ : π ≠ 0) :
    letI := groupObject (A := A) R F k K hk π hker hπ
    IsMonHom (comparisonOver (A := A) R F k K π) := by
  letI := groupObject (A := A) R F k K hk π hker hπ
  constructor
  · have h := (comparisonPointsHom (A := A) R F k K hk π hker hπ (𝟙_ (LiftableReduction.DilatationGroup.FlatTest (A := A)))).map_one
    simp only [comparisonPointsHom_eq, Hom.one_def] at h
    change (toUnit (𝟙_ (Over (Base (A := A)))) ≫ η) ≫ comparisonOver (A := A) R F k K π =
      toUnit (𝟙_ (Over (Base (A := A)))) ≫ η at h
    simpa only [toUnit_unit, Category.id_comp] using h
  · let p : (testObject (A := A) R F k K π ⊗ testObject (A := A) R F k K π).obj ⟶ Over.mk (projection (A := A) R F k K π) :=
      fst (Over.mk (projection (A := A) R F k K π)) (Over.mk (projection (A := A) R F k K π))
    let q : (testObject (A := A) R F k K π ⊗ testObject (A := A) R F k K π).obj ⟶ Over.mk (projection (A := A) R F k K π) :=
      snd (Over.mk (projection (A := A) R F k K π)) (Over.mk (projection (A := A) R F k K π))
    have h := (comparisonPointsHom (A := A) R F k K hk π hker hπ
      (testObject (A := A) R F k K π ⊗ testObject (A := A) R F k K π)).map_mul p q
    simp only [comparisonPointsHom_eq] at h
    change (fst (Over.mk (projection (A := A) R F k K π)) (Over.mk (projection (A := A) R F k K π)) *
        snd (Over.mk (projection (A := A) R F k K π)) (Over.mk (projection (A := A) R F k K π))) ≫ comparisonOver (A := A) R F k K π =
      (fst (Over.mk (projection (A := A) R F k K π)) (Over.mk (projection (A := A) R F k K π)) ≫ comparisonOver (A := A) R F k K π) *
        (snd (Over.mk (projection (A := A) R F k K π)) (Over.mk (projection (A := A) R F k K π)) ≫ comparisonOver (A := A) R F k K π) at h
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using h

/-- The comparison also preserves inverse. -/
theorem comparison_inv (hπ : π ≠ 0) :
    letI := groupObject (A := A) R F k K hk π hker hπ
    GrpObj.inv ≫ comparisonOver (A := A) R F k K π =
      comparisonOver (A := A) R F k K π ≫ GrpObj.inv := by
  letI := groupObject (A := A) R F k K hk π hker hπ
  letI := comparison_isMonHom (A := A) R F k K hk π hker hπ
  exact GrpObj.inv_hom (comparisonOver (A := A) R F k K π)

/-- The literal comparison is injective on every flat scheme's points. -/
theorem comparisonPointsHom_injective (hπ : π ≠ 0)
    (X : LiftableReduction.DilatationGroup.FlatTest (A := A)) :
    Function.Injective (comparisonPointsHom (A := A) R F k K hk π hker hπ X) := by
  letI := groupObject (A := A) R F k K hk π hker hπ
  intro x y h
  change (globalPointsMulEquiv R X.obj).symm ((pointsMulEquiv (A := A) R F k K hk π hker hπ X x).val) =
    (globalPointsMulEquiv R X.obj).symm ((pointsMulEquiv (A := A) R F k K hk π hker hπ X y).val) at h
  apply (pointsMulEquiv (A := A) R F k K hk π hker hπ X).injective
  exact Subtype.ext ((globalPointsMulEquiv R X.obj).symm.injective h)

section WholePoints
open IsLocalRing
variable [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]

/-- Whole finite étale scheme points retain the exact comparison, without a supplied reduction. -/
def etaleSchemePointsEquiv (hπ : Irreducible π)
    (hr : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    (affine (A := A) O ⟶ affine (A := A) (Ring (A := A) R F k (AlgebraicClosure k) π)) ≃
      (affine (A := A) O ⟶ affine (A := A) R) := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  exact (coordinatesEquiv (Ring (A := A) R F k (AlgebraicClosure k) π)).trans
    (etalePointsEquiv (A := A) R F k π hπ hr)

omit [Fintype k] in
/-- The whole scheme-point equivalence is literal postcomposition. -/
theorem etaleSchemePointsEquiv_apply (hπ : Irreducible π)
    (hr : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    ∀ g : affine (A := A) O ⟶ affine (A := A) (Ring (A := A) R F k (AlgebraicClosure k) π),
    etaleSchemePointsEquiv (A := A) R F k π hπ hr g =
      g ≫ comparisonOver (A := A) R F k (AlgebraicClosure k) π := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  intro g
  change affineMap ((coordinates (Ring (A := A) R F k (AlgebraicClosure k) π) g).comp _) =
    g ≫ affineMap _
  rw [affineMap_comp, affineMap_coordinates]

/-- Every finite étale target, including zero/nonlocal targets, has the same point group. -/
def etaleSchemePointsMulEquiv (hπ : Irreducible π)
    (hr : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    letI : GrpObj (affine (A := A) (Ring (A := A) R F k (AlgebraicClosure k) π)) :=
      groupObject (A := A) R F k (AlgebraicClosure k) hk π
      (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero
    (affine (A := A) O ⟶ affine (A := A) (Ring (A := A) R F k (AlgebraicClosure k) π)) ≃*
      (affine (A := A) O ⟶ affine (A := A) R) := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  letI : GrpObj (affine (A := A) (Ring (A := A) R F k (AlgebraicClosure k) π)) :=
    groupObject (A := A) R F k (AlgebraicClosure k) hk π
    (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero
  letI : GrpObj (Over.mk (projection (A := A) R F k (AlgebraicClosure k) π)) :=
    groupObject (A := A) R F k (AlgebraicClosure k) hk π
      (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero
  letI : IsMonHom (comparisonOver (A := A) R F k (AlgebraicClosure k) π) :=
    comparison_isMonHom (A := A) R F k (AlgebraicClosure k) hk π
    (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero
  refine { toEquiv := etaleSchemePointsEquiv (A := A) R F k π hπ hr, map_mul' := ?_ }
  intro x y
  change etaleSchemePointsEquiv (A := A) R F k π hπ hr (x * y) =
    etaleSchemePointsEquiv (A := A) R F k π hπ hr x * etaleSchemePointsEquiv (A := A) R F k π hπ hr y
  simp only [etaleSchemePointsEquiv_apply]
  exact MonObj.mul_comp
    (M := Over.mk (projection (A := A) R F k (AlgebraicClosure k) π))
    x y (comparisonOver (A := A) R F k (AlgebraicClosure k) π)

omit [Fintype k] in
/-- The whole comparison is natural along all finite étale target maps. -/
theorem etaleSchemePointsEquiv_natural
    {U : Type u} [CommRing U] [Algebra A U] [Module.Finite A U] [Algebra.Etale A U]
    (hπ : Irreducible π) (hr : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (φ : O →ₐ[A] U) :
    letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    ∀ g : affine (A := A) O ⟶ affine (A := A) (Ring (A := A) R F k (AlgebraicClosure k) π),
      etaleSchemePointsEquiv (A := A) R F k π hπ hr (affineMap φ ≫ g) =
        affineMap φ ≫ etaleSchemePointsEquiv (A := A) R F k π hπ hr g := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  intro g
  simp only [etaleSchemePointsEquiv_apply]
  exact Category.assoc (affineMap φ) g (comparisonOver (A := A) R F k (AlgebraicClosure k) π)
end WholePoints
end LocalDensityMass.AffineEtaleReduction.Dilatation

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
  (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
attribute [local instance] Over.cartesianMonoidalCategory
local instance comparisonBaseCommRing : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _

/-- The second step comparison preserves the first and second group laws. -/
theorem secondComparison_isMonHom :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    letI : GrpObj (Over.mk (AffineEtaleReduction.Dilatation.projection (A := A)
      (Ring H F k K π) F k K π)) :=
        secondGroupObject H F k K hk π hker hπ
    IsMonHom (AffineEtaleReduction.Dilatation.comparisonOver (A := A) (Ring H F k K π) F k K π) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  letI : GrpObj (Over.mk (AffineEtaleReduction.Dilatation.projection (A := A)
    (Ring H F k K π) F k K π)) :=
      secondGroupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.Dilatation.comparison_isMonHom (A := A) (Ring H F k K π) F k K hk π hker hπ
end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- Scalar maps derive the second comparison diagrams. -/
theorem geometricSecondCenterDilatationComparison_isMonHom (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
      Ideal.Quotient.commRing _
    letI : GrpObj (AffineEtaleReduction.affine (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
        L.geometricFullCenterDilatationGroup D
    letI : GrpObj (Over.mk (AffineEtaleReduction.Dilatation.projection (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) F κ (AlgebraicClosure κ)
      D.uniformizer)) := L.geometricSecondCenterDilatationGroup D
    IsMonHom (AffineEtaleReduction.Dilatation.comparisonOver (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) F κ (AlgebraicClosure κ)
      D.uniformizer) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  letI : GrpObj (Over.mk (AffineEtaleReduction.Dilatation.projection (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) F κ (AlgebraicClosure κ)
    D.uniformizer)) := L.geometricSecondCenterDilatationGroup D
  exact AffineEtaleReduction.Dilatation.comparison_isMonHom (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) F κ (AlgebraicClosure κ)
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
end LocalDensityMass.BasedLattice
