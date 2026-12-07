import LocalDensityMass.Manuscript.Section06.IntegralLieLattice
import LocalDensityMass.LocalDensity.Dyadic.PhysicalExteriorInjective
import Mathlib.Algebra.Module.Submodule.Map

/-! JL-to-Lie lattice isomorphism.
Every map is the same rho/cotangent comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Matrix CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The cotangent dual identifies with its proved whole rho(JL). -/
def cotangentIntegralExteriorLieEquiv :
    (AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) ≃ₗ[A]
        L.integralExteriorLieImage D := by
  let f := LinearMap.codRestrict (L.integralExteriorLieImage D)
    (L.identityDualFieldMatrix D m)
    (fun ell => L.identityDualMatrix_mem_integralExteriorLieImage D m hm ell)
  apply LinearEquiv.ofBijective f
  constructor
  · intro ell eta h
    apply L.identityDualFieldMatrix_injective D m
    exact congrArg Subtype.val h
  · rintro ⟨X,hX⟩
    have hr : X ∈ L.physicalLieImage D m := by
      rw [L.physicalLieImage_eq_integralExteriorLieImage D m hm]
      exact hX
    obtain ⟨ell,hell⟩ := hr
    exact ⟨ell,Subtype.ext hell⟩

/-- The entire comparison matrix remains exactly the one. -/
theorem cotangentIntegralExteriorLieEquiv_val
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    (L.cotangentIntegralExteriorLieEquiv D m hm ell).val =
      L.identityDualFieldMatrix D m ell := rfl

/-- The map ρ restricts to an A-linear isomorphism from J_L to the integral Lie lattice. -/
def integralExteriorCotangentEquiv :
    L.integralExteriorLattice D ≃ₗ[A]
      (AffineEtaleReduction.identityDifferential (A := A)
        (L.geometricDilatationStage D m).carrier →ₗ[A] A) :=
  (Submodule.equivMapOfInjective (L.exteriorLieMap.restrictScalars A)
    L.exteriorLieMap_injective (L.integralExteriorLattice D)).trans
      (L.cotangentIntegralExteriorLieEquiv D m hm).symm

/-- The restricted isomorphism sends each element of J_L to its matrix under ρ. -/
theorem integralExteriorCotangentEquiv_matrix (z : L.integralExteriorLattice D) :
    L.identityDualFieldMatrix D m (L.integralExteriorCotangentEquiv D m hm z) =
      L.exteriorLieMap z.val := by
  let e := L.cotangentIntegralExteriorLieEquiv D m hm
  let r : L.integralExteriorLattice D ≃ₗ[A] L.integralExteriorLieImage D :=
    Submodule.equivMapOfInjective (L.exteriorLieMap.restrictScalars A)
      L.exteriorLieMap_injective (L.integralExteriorLattice D)
  change L.identityDualFieldMatrix D m (e.symm (r z)) = _
  calc
    _ = (e (e.symm (r z))).val :=
      (L.cotangentIntegralExteriorLieEquiv_val D m hm _).symm
    _ = (r z).val := congrArg Subtype.val (e.apply_symm_apply (r z))
    _ = _ := rfl

/-- The entire inverse retains the same cotangent comparison. -/
theorem integralExteriorCotangentEquiv_symm_matrix
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    L.exteriorLieMap ((L.integralExteriorCotangentEquiv D m hm).symm ell).val =
      L.identityDualFieldMatrix D m ell := by
  have h := L.integralExteriorCotangentEquiv_matrix D m hm
    ((L.integralExteriorCotangentEquiv D m hm).symm ell)
  rw [(L.integralExteriorCotangentEquiv D m hm).apply_symm_apply] at h
  exact h.symm

-- Finite-free JL basis/fullness,finite cutoff,Cho determinant/volume,N/beta_L/density remain separate.
end LocalDensityMass.BasedLattice
