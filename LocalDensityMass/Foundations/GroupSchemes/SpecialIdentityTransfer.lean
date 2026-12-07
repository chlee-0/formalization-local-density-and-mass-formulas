import LocalDensityMass.Foundations.GroupSchemes.SpecialIdentityComparison

/-! Generic kernel reflection under the explicit domain hypothesis on the special ambient local ring. The source domain hypothesis is still open. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SpecialIdentity
open AffineEtaleReduction
universe u
variable {A R F : Type u} [CommRing A] [IsLocalRing A] [IsDomain A]
  [CommRing R] [Algebra A R] [Field F] [Algebra A F] [IsFractionRing A F]
variable (F) (ε : R →ₐ[A] A)

omit [IsLocalRing A] in
/-- In a domain with an integral counit, fraction extension and rational
identity localization both inject. No generic algebra comparison is assumed. -/
theorem genericCoefficients_injective_of_domain [IsDomain R] :
    Function.Injective (genericCoefficients F ε) := by
  letI : Algebra R (F ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid R (nonZeroDivisors A)
  have hM : M ≤ nonZeroDivisors R := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hz
    have he := congrArg ε hz
    rw [ε.commutes, map_zero] at he
    exact nonZeroDivisors.ne_zero ha he
  haveI : IsLocalization M (F ⊗[A] R) := inferInstance
  haveI : IsDomain (F ⊗[A] R) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  have hi : Function.Injective (algebraMap R (F ⊗[A] R)) := IsLocalization.injective _ hM
  have hT : (RationalIdentity.pointIdeal (IdentityDifferential.tensorCounit R ε F)).primeCompl ≤
      nonZeroDivisors (F ⊗[A] R) := by
    intro z hz
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro he
    apply hz
    change IdentityDifferential.tensorCounit R ε F z = 0
    rw [he, map_zero]
  have hj : Function.Injective (algebraMap (F ⊗[A] R) (GenericPoint F ε)) :=
    IsLocalization.injective _ hT
  exact hj.comp hi

omit [IsDomain A] in
/-- Scalar localization at the special point retains its generic counit. -/
theorem specialCoefficient_point :
    (localCounit ε).comp (IsScalarTower.toAlgHom A R (PointRing ε)) = ε := by
  ext r
  exact localCounit_algebraMap ε r

/-- The generic local ring maps to the generic local ring of the special ring, using the same integral localization map and counits. -/
def genericSpecialComparison : GenericPoint F ε →ₐ[F] GenericPoint F (localCounit ε) :=
  RationalIdentity.comparison _ _
    (IdentityDifferential.scalarComparison R F (IsScalarTower.toAlgHom A R (PointRing ε)))
    (IdentityDifferential.scalarComparison_point R ε F (localCounit ε)
      (IsScalarTower.toAlgHom A R (PointRing ε)) (specialCoefficient_point ε))

omit [IsDomain A] [IsFractionRing A F] in
/-- The entire special-to-generic map factors the special ring's fraction/generic-identity coefficients. -/
theorem genericSpecial_square :
    ((genericSpecialComparison F ε).restrictScalars A).comp (toGeneric F ε) =
      genericCoefficients F (localCounit ε) := by
  apply IsLocalization.algHom_ext (W := (pointIdeal ε).primeCompl)
  ext r
  change genericSpecialComparison F ε (toGeneric F ε (algebraMap R (PointRing ε) r)) =
    genericCoefficients F (localCounit ε) (algebraMap R (PointRing ε) r)
  rw [toGeneric_algebraMap, genericCoefficients_apply, genericCoefficients_apply,
    genericSpecialComparison, RationalIdentity.comparison_algebraMap]
  rfl

/-- A domain hypothesis on the special ring suffices for injectivity of
its same map to the generic identity. No global ambient domain is needed. -/
theorem toGeneric_injective_of_domain [IsDomain (PointRing ε)] :
    Function.Injective (toGeneric F ε) := by
  intro x y hxy
  apply genericCoefficients_injective_of_domain F (localCounit ε)
  have h := genericSpecial_square F ε
  exact (DFunLike.congr_fun h x).symm.trans
    ((congrArg (genericSpecialComparison F ε) hxy).trans (DFunLike.congr_fun h y))

end LocalDensityMass.SpecialIdentity

namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B F : Type u} [CommRing A] [IsLocalRing A] [IsDomain A] [CommRing B]
  [Algebra A B] [IsNoetherianRing A] [Field F] [Algebra A F] [IsFractionRing A F]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n) (F)
  (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- Conditional SPECIAL identity bijectivity: generic kernel vanishing is already
proved, while the exact special ambient local domain remains an explicit hypothesis. -/
theorem specialLocalComparison_bijective_of_domain
    [IsDomain (SpecialAmbientIdentity G a c ε hε)]
    (hg : GenericLocalKernelConclusion G a c F ε hε) :
    Function.Bijective (specialLocalComparison G a c ε hε) :=
  specialLocalComparison_bijective_of_injective G a c F ε hε hg
    (SpecialIdentity.toGeneric_injective_of_domain F (specialAmbientCounit G a c ε hε))

end LocalDensityMass.IdentityJacobianChart
