import LocalDensityMass.Foundations.GroupSchemes.OrbitInfinitesimalCore

/-! Formal etaleness and openness from whole square-zero orbit lifts.
The only generic input is Frobenius rigidity. The scalar Frobenius
constructs it. No tangent criterion or Lang surjectivity is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.OrbitInfinitesimal
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
variable (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
variable (F : R →ₐ[k] R) (hF : ConstantOnSquareZero F)
variable (x : affine (A := k) k ⟶ affine (A := k) R)

include hF in
/-- The entire orbit coordinate map is formally etale by unique lifts. -/
theorem orbit_formallyEtale [Algebra.FormallySmooth k R] :
    (coordinates R (LangCotangent.orbit R F x)).toRingHom.FormallyEtale := by
  let orbitMap := coordinates R (LangCotangent.orbit R F x)
  letI : Algebra R R := orbitMap.toRingHom.toAlgebra
  letI : SMul R R := (inferInstance : Algebra R R).toSMul
  letI : IsScalarTower k R R := IsScalarTower.of_algebraMap_eq (fun a => (orbitMap.commutes a).symm)
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro C _ _ I hI
  letI : Algebra k C := Algebra.compHom C (algebraMap k R)
  letI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  constructor
  · intro p q h
    have he : p.restrictScalars k = q.restrictScalars k := by
      apply orbit_lift_unique R F hF x I hI
      · ext r
        exact DFunLike.congr_fun h r
      · ext r
        exact (p.commutes r).trans (q.commutes r).symm
    exact AlgHom.ext (fun r => DFunLike.congr_fun he r)
  · intro p
    have hp : (p.restrictScalars k).comp orbitMap =
        (Ideal.Quotient.mkₐ k I).comp (IsScalarTower.toAlgHom k R C) := by
      ext r
      exact p.commutes r
    obtain ⟨q, hq, hqorbitMap⟩ := exists_orbit_lift R F hF x I hI
      (p.restrictScalars k) (IsScalarTower.toAlgHom k R C) hp
    refine ⟨{ __ := q.toRingHom, commutes' := fun r => DFunLike.congr_fun hqorbitMap r }, ?_⟩
    ext r
    exact DFunLike.congr_fun hq r

/-- Finite presentation over the base-survives along the entire orbit map. -/
theorem orbit_finitePresentation [Algebra.FiniteType k R] [IsNoetherianRing R] :
    (coordinates R (LangCotangent.orbit R F x)).toRingHom.FinitePresentation := by
  let orbitMap := coordinates R (LangCotangent.orbit R F x)
  letI : Algebra R R := orbitMap.toRingHom.toAlgebra
  letI : SMul R R := (inferInstance : Algebra R R).toSMul
  letI : IsScalarTower k R R := IsScalarTower.of_algebraMap_eq (fun a => (orbitMap.commutes a).symm)
  letI : Algebra.FiniteType R R := Algebra.FiniteType.of_restrictScalars_finiteType k R R
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

include hF in
/-- Literal orbit coordinate algebra is etale; no field-point or differential certificate. -/
theorem orbit_etale [Algebra.Smooth k R] [IsNoetherianRing R] :
    letI : Algebra R R := (coordinates R (LangCotangent.orbit R F x)).toRingHom.toAlgebra
    Algebra.Etale R R := by
  let orbitMap := coordinates R (LangCotangent.orbit R F x)
  letI : Algebra R R := orbitMap.toRingHom.toAlgebra
  letI : SMul R R := (inferInstance : Algebra R R).toSMul
  letI : Algebra.FormallyEtale R R := orbit_formallyEtale R F hF x
  letI : Algebra.FinitePresentation R R := orbit_finitePresentation R F x
  exact ⟨inferInstance, inferInstance⟩

include hF in
/-- The same scheme orbit is smooth, from its entire coordinate algebra. -/
theorem orbit_smooth [Algebra.Smooth k R] [IsNoetherianRing R] :
    Smooth (LangCotangent.orbit R F x).left := by
  let orbitMap := coordinates R (LangCotangent.orbit R F x)
  letI : Algebra R R := orbitMap.toRingHom.toAlgebra
  letI : SMul R R := (inferInstance : Algebra R R).toSMul
  letI : Algebra.Etale R R := orbit_etale R F hF x
  rw [← affineMap_coordinates R (LangCotangent.orbit R F x)]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

include hF in
/-- The whole orbit SCHEME map is open, including every non-closed point. -/
theorem orbit_isOpenMap [Algebra.Smooth k R] [IsNoetherianRing R] :
    IsOpenMap (LangCotangent.orbit R F x).left := by
  letI : Smooth (LangCotangent.orbit R F x).left := orbit_smooth R F hF x
  exact (LangCotangent.orbit R F x).left.isOpenMap
end LocalDensityMass.OrbitInfinitesimal

namespace LocalDensityMass.ScalarLang
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (κ : Type u) [Field κ] [Fintype κ]
variable (R : Type u) [CommRing R] [Algebra κ R] [GrpObj (affine (A := κ) R)]
variable (E : Type u) [Field E] [Algebra κ E]
local instance openRight : Algebra E (R ⊗[κ] E) := Algebra.TensorProduct.rightAlgebra
local instance openGroup : GrpObj (affine (A := E) (R ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) R E
variable [Algebra.Smooth κ R]

/-- Smoothness of the kernel survives on the same right scalar tensor group. -/
def scalarSmooth : Algebra.Smooth E (R ⊗[κ] E) :=
  Algebra.Smooth.of_equiv (Algebra.TensorProduct.commRight κ E R)

/-- Scalar orbit coordinate algebra is etale, with full right field coefficients retained. -/
theorem orbit_etale (x : affine (A := E) E ⟶ affine (A := E) (R ⊗[κ] E)) :
    letI : Algebra (R ⊗[κ] E) (R ⊗[κ] E) := (coordinates _ (orbit κ R E x)).toRingHom.toAlgebra
    Algebra.Etale (R ⊗[κ] E) (R ⊗[κ] E) := by
  letI := scalarSmooth κ R E
  letI := Algebra.FiniteType.isNoetherianRing E (R ⊗[κ] E)
  exact OrbitInfinitesimal.orbit_etale (R ⊗[κ] E) (FiniteFieldScheme.scalarCoordinateFrobenius κ R E)
    (OrbitInfinitesimal.scalarFrobenius_constantOnSquareZero κ R E) x

/-- Same scalar twisted orbit scheme map is smooth. -/
theorem orbit_smooth (x : affine (A := E) E ⟶ affine (A := E) (R ⊗[κ] E)) :
    Smooth (orbit κ R E x).left := by
  letI := scalarSmooth κ R E
  letI := Algebra.FiniteType.isNoetherianRing E (R ⊗[κ] E)
  exact OrbitInfinitesimal.orbit_smooth (R ⊗[κ] E) (FiniteFieldScheme.scalarCoordinateFrobenius κ R E)
    (OrbitInfinitesimal.scalarFrobenius_constantOnSquareZero κ R E) x

/-- Orbit is open on the whole scalar scheme, not only its closed-point set. -/
theorem orbit_isOpenMap (x : affine (A := E) E ⟶ affine (A := E) (R ⊗[κ] E)) :
    IsOpenMap (orbit κ R E x).left := by
  letI : Smooth (orbit κ R E x).left := orbit_smooth κ R E x
  exact (orbit κ R E x).left.isOpenMap

/-- The whole twisted orbit scheme image is an open subset. -/
theorem orbit_range_isOpen (x : affine (A := E) E ⟶ affine (A := E) (R ⊗[κ] E)) :
    IsOpen (Set.range (orbit κ R E x).left) := (orbit_isOpenMap κ R E x).isOpen_range

/-- The scalar Lang scheme map is smooth. -/
theorem lang_smooth : Smooth (lang κ R E).left := by
  rw [lang_eq_orbit_one]
  exact orbit_smooth κ R E 1

/-- The entire scalar Lang scheme map is open. -/
theorem lang_isOpenMap : IsOpenMap (lang κ R E).left := by
  rw [lang_eq_orbit_one]
  exact orbit_isOpenMap κ R E 1

/-- Its entire prime-space image is open; geometric point surjectivity is a separate theorem. -/
theorem lang_range_isOpen : IsOpen (Set.range (lang κ R E).left) :=
  (lang_isOpenMap κ R E).isOpen_range
end LocalDensityMass.ScalarLang
