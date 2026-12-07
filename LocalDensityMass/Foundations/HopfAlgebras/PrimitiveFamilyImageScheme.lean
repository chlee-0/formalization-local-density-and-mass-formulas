import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveFamilyImage
import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveProductCoordinates
import LocalDensityMass.Geometry.Smoothening.InjectiveSmoothTargetGroupFlat
import LocalDensityMass.Geometry.Smoothening.FiniteFieldReducedGroupSmooth

/-! Finite primitive image polynomial quotient/closed group inclusion.
Reducedness is used only in the explicit reduced-source FF case. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.PrimitiveFamilyImage
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] {n : ℕ} (r : Fin n → R)
  (hr : ∀ i, comultiplication (A := k) R (r i) = 1 ⊗ₜ[k] r i + r i ⊗ₜ[k] 1)
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownProduct : GrpObj (FiniteAdditiveProductCoordinates.object k n) :=
  ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors k n)

def polynomialEval : MvPolynomial (Fin n) k →ₐ[k] algebra (k := k) R r :=
  MvPolynomial.aeval (generator (k := k) R r)

theorem polynomial_triangle : (algebra (k := k) R r).val.comp (polynomialEval (k := k) R r) =
    MvPolynomial.aeval r := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [polynomialEval,generator]

theorem polynomial_surjective : Function.Surjective (polynomialEval (k := k) R r) := by
  intro b
  have hb : b.val ∈ (MvPolynomial.aeval r : MvPolynomial (Fin n) k →ₐ[k] R).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact b.property
  obtain ⟨p,hp⟩ := hb
  refine ⟨p,?_⟩
  apply Subtype.val_injective
  change (algebra (k := k) R r).val (polynomialEval (k := k) R r p) = b.val
  rw [← AlgHom.comp_apply,polynomial_triangle]
  exact hp

theorem finiteType : Algebra.FiniteType k (algebra (k := k) R r) :=
  Algebra.FiniteType.of_surjective (polynomialEval (k := k) R r) (polynomial_surjective (k := k) R r)

def inclusion : affine (A := k) (algebra (k := k) R r) ⟶ FiniteAdditiveProductCoordinates.object k n :=
  Pi.lift fun i => AffinePrimitiveAdditiveMap.map (k := k) (algebra (k := k) R r) (generator (k := k) R r i)

include hr in
theorem inclusion_isMonHom :
    letI := group (k := k) R r hr
    IsMonHom (inclusion (k := k) R r) := by
  letI := group (k := k) R r hr
  letI := AffineHopf.hopf (k := k) (algebra (k := k) R r)
  letI : ∀ i : Fin n, IsMonHom (AffinePrimitiveAdditiveMap.map (k := k)
      (algebra (k := k) R r) (generator (k := k) R r i)) :=
    fun i => AffinePrimitiveAdditiveMap.primitive_isMonHom _ _
      ((AffineHopf.primitive_iff _ _).mpr (generator_comul (k := k) R r hr i))
  exact ProductGroup.lift_isMonHom _ _

theorem inclusion_polynomial : inclusion (k := k) R r ≫ (FiniteAdditiveProductCoordinates.iso k n).hom =
    affineMap (polynomialEval (k := k) R r) := by
  apply FiniteAdditiveProductCoordinates.hom_ext
  intro i
  rw [Category.assoc,FiniteAdditiveProductCoordinates.iso_hom_projection]
  change (Pi.lift (fun j => AffinePrimitiveAdditiveMap.map (k := k)
      (algebra (k := k) R r) (generator (k := k) R r j))) ≫
      Pi.π (FiniteAdditiveProductCoordinates.factors k n) i =
    affineMap (polynomialEval (k := k) R r) ≫ FiniteAdditiveProductCoordinates.projection k n i
  rw [Pi.lift_comp_π]
  change affineMap (AffinePrimitiveAdditiveMap.coordinateMap (k := k) (algebra (k := k) R r)
      (generator (k := k) R r i)) = affineMap (polynomialEval (k := k) R r) ≫
        affineMap (MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => (MvPolynomial.X i : MvPolynomial (Fin n) k))
  rw [← affineMap_comp]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨j⟩
  cases j
  simp [AffinePrimitiveAdditiveMap.map,AffinePrimitiveAdditiveMap.coordinateMap,polynomialEval]

theorem inclusion_closed : IsClosedImmersion (inclusion (k := k) R r).left := by
  have he : inclusion (k := k) R r = affineMap (polynomialEval (k := k) R r) ≫
      (FiniteAdditiveProductCoordinates.iso k n).inv := by
    rw [← inclusion_polynomial,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  letI : IsClosedImmersion (affineMap (polynomialEval (k := k) R r)).left :=
    IsClosedImmersion.spec_of_surjective _ (polynomial_surjective (k := k) R r)
  rw [he]
  change IsClosedImmersion (_ ≫ _)
  infer_instance
theorem factor_generator (i : Fin n) : projection (k := k) R r ≫
    AffinePrimitiveAdditiveMap.map (k := k) (algebra (k := k) R r) (generator (k := k) R r i) =
    AffinePrimitiveAdditiveMap.map (k := k) R (r i) := by
  change affineMap _ ≫ affineMap _ = affineMap _
  rw [← affineMap_comp]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨j⟩
  cases j
  simp [AffinePrimitiveAdditiveMap.coordinateMap,generator]

theorem factor_product : projection (k := k) R r ≫ inclusion (k := k) R r =
    Pi.lift (fun i => AffinePrimitiveAdditiveMap.map (k := k) R (r i)) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,Pi.lift_comp_π]
  change projection (k := k) R r ≫ ((Pi.lift _) ≫ Pi.π _ i) = _
  rw [Pi.lift_comp_π]
  exact factor_generator (k := k) R r i
end LocalDensityMass.PrimitiveFamilyImage
