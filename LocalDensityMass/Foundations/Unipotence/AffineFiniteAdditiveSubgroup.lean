import LocalDensityMass.Foundations.LocalFields.FiniteMonogenicCoordinate
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedCoordinateSurjectivity
import Mathlib.Algebra.MvPolynomial.Equiv

/-! A finite closed additive subgroup supplies its monic quotient
and whole coordinate group maps. No defining polynomial or Hopf certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineFiniteAdditiveSubgroup
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [Module.Finite k R] [GrpObj (affine (A := k) R)]
local instance subgroupGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
  [IsClosedImmersion j.left] [IsMonHom j]

def generator : R := coordinates (AdditiveGroupScheme.Ring k) j (AdditiveGroupScheme.coordinate k)

theorem generator_map : AffinePrimitiveAdditiveMap.map (k := k) R (generator R j) = j :=
  AffinePrimitiveAdditiveMap.map_coordinate R j

local instance generatorIsMonHom : IsMonHom (AffinePrimitiveAdditiveMap.map (k := k) R (generator R j)) := by
  rw [generator_map R j]
  infer_instance

theorem generator_comul : comultiplication (A := k) R (generator R j) =
    1 ⊗ₜ[k] generator R j + generator R j ⊗ₜ[k] 1 :=
  AffinePrimitiveAdditiveMap.comul_of_isMonHom R (generator R j)

theorem generator_counit : counit (A := k) R (generator R j) = 0 := by
  letI := AffineHopf.hopf (k := k) R
  exact AffineHopf.primitive_counit R (generator R j)
    ((AffineHopf.primitive_iff R _).mpr (generator_comul R j))

theorem generator_coinverse : coinverse (A := k) R (generator R j) = -generator R j := by
  letI := AffineHopf.hopf (k := k) R
  exact AffineHopf.primitive_coinverse R (generator R j)
    ((AffineHopf.primitive_iff R _).mpr (generator_comul R j))

def univariate : Polynomial k →ₐ[k] R := Polynomial.aeval (generator R j)

theorem univariate_eq : univariate R j = (coordinates (AdditiveGroupScheme.Ring k) j).comp
    (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).symm.toAlgHom := by
  apply Polynomial.algHom_ext
  simp only [univariate,Polynomial.aeval_X,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
  have hx : (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).symm Polynomial.X =
      AdditiveGroupScheme.coordinate k := by
    apply (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).injective
    rw [AlgEquiv.apply_symm_apply]
    erw [MvPolynomial.uniqueAlgEquiv_apply]
    simp [AdditiveGroupScheme.coordinate]
  rw [hx]
  rfl

theorem univariate_surjective : Function.Surjective (univariate R j) := by
  rw [univariate_eq R j]
  exact (FiniteFunctionGroup.closed_coordinates_surjective j).comp
    (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).symm.surjective

def polynomial : Polynomial k := FiniteMonogenicCoordinate.polynomial (k := k) (generator R j)

theorem polynomial_monic : (polynomial R j).Monic := FiniteMonogenicCoordinate.monic _

theorem polynomial_kernel : RingHom.ker (univariate R j).toRingHom =
    Ideal.span ({polynomial R j} : Set (Polynomial k)) := FiniteMonogenicCoordinate.kernel_eq _

def quotientEquiv : AdjoinRoot (polynomial R j) ≃ₐ[k] R :=
  FiniteMonogenicCoordinate.quotientEquiv (generator R j) (univariate_surjective R j)

theorem quotientEquiv_root : quotientEquiv R j (AdjoinRoot.root _) = generator R j :=
  FiniteMonogenicCoordinate.quotientEquiv_root _ _

theorem quotientEquiv_symm_generator : (quotientEquiv R j).symm (generator R j) = AdjoinRoot.root _ :=
  FiniteMonogenicCoordinate.quotientEquiv_symm_generator _ _

abbrev Quotient := AdjoinRoot (polynomial R j)

def delta : Quotient R j →ₐ[k] Quotient R j ⊗[k] Quotient R j :=
  (Algebra.TensorProduct.map (quotientEquiv R j).symm.toAlgHom (quotientEquiv R j).symm.toAlgHom).comp
    ((comultiplication (A := k) R).comp (quotientEquiv R j).toAlgHom)

def epsilon : Quotient R j →ₐ[k] k := (counit (A := k) R).comp (quotientEquiv R j).toAlgHom

def sigma : Quotient R j →ₐ[k] Quotient R j :=
  (quotientEquiv R j).symm.toAlgHom.comp ((coinverse (A := k) R).comp (quotientEquiv R j).toAlgHom)

theorem delta_root : delta R j (AdjoinRoot.root _) =
    1 ⊗ₜ[k] AdjoinRoot.root (polynomial R j) + AdjoinRoot.root (polynomial R j) ⊗ₜ[k] 1 := by
  simp only [delta,AlgHom.comp_apply,AlgEquiv.coe_algHom,
    quotientEquiv_root,generator_comul,map_add,Algebra.TensorProduct.map_tmul,map_one,
    quotientEquiv_symm_generator]

theorem epsilon_root : epsilon R j (AdjoinRoot.root _) = 0 := by
  simp [epsilon,quotientEquiv_root,generator_counit]

theorem sigma_root : sigma R j (AdjoinRoot.root _) = -AdjoinRoot.root (polynomial R j) := by
  simp [sigma,quotientEquiv_root,generator_coinverse,quotientEquiv_symm_generator]

/-- Both inverse scalar maps retain the entire coproduct. -/
theorem initial_delta :
    (Algebra.TensorProduct.map (quotientEquiv R j).toAlgHom (quotientEquiv R j).toAlgHom).comp
      (delta R j) = (comultiplication (A := k) R).comp (quotientEquiv R j).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  simp [delta_root,quotientEquiv_root,generator_comul]

theorem initial_sigma : (quotientEquiv R j).toAlgHom.comp (sigma R j) =
    (coinverse (A := k) R).comp (quotientEquiv R j).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  simp [sigma_root,quotientEquiv_root,generator_coinverse]
end LocalDensityMass.AffineFiniteAdditiveSubgroup

namespace LocalDensityMass.AffineFiniteAdditiveSubgroup
open CategoryTheory AlgebraicGeometry AffineEtaleReduction
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [Module.Finite k R] [GrpObj (affine (A := k) R)]
local instance quotientIsoGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
  [IsClosedImmersion j.left] [IsMonHom j]

def quotientAffineIso : affine (A := k) (Quotient R j) ≅ affine (A := k) R where
  hom := affineMap (quotientEquiv R j).symm.toAlgHom
  inv := affineMap (quotientEquiv R j).toAlgHom
  hom_inv_id := by
    rw [← affineMap_comp]
    have he : (quotientEquiv R j).symm.toAlgHom.comp (quotientEquiv R j).toAlgHom =
        AlgHom.id k (Quotient R j) := by ext x; simp
    rw [he]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  inv_hom_id := by
    rw [← affineMap_comp]
    have he : (quotientEquiv R j).toAlgHom.comp (quotientEquiv R j).symm.toAlgHom =
        AlgHom.id k R := by ext x; simp
    rw [he]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
end LocalDensityMass.AffineFiniteAdditiveSubgroup
