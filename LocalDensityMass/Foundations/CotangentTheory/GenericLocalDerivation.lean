import LocalDensityMass.Geometry.Smoothening.IntegralTangentDerivation
import LocalDensityMass.Foundations.LocalFields.GenericLocalDVR

/-! The proof's derivation at the same special-fibre prime.
The stalk and scalar comparisons are retained. No receiving ring,
DVR,derivative or matrix law is supplied by the caller. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory specialPrime_prime
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (ell : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A)

/-- The localized point defines its A-derivation at the prime. -/
def specialTangentDerivation :
    Derivation A (Localization.AtPrime (L.specialPrime D m q))
      (Localization.AtPrime (L.specialPrime D m q)) :=
  L.integralLocalizedTangentDerivation D m ell
    (Localization.AtPrime (L.specialPrime D m q))
    (L.specialPrime D m q).primeCompl

/-- Every B coefficient is differentiated by the translated deformation. -/
theorem specialTangentDerivation_coefficient
    (b : (L.geometricDilatationStage D m).carrier) :
    L.specialTangentDerivation D m q ell
      (algebraMap (L.geometricDilatationStage D m).carrier
        (Localization.AtPrime (L.specialPrime D m q)) b) =
      (L.integralTranslatedDualCoordinates D m ell
        (Localization.AtPrime (L.specialPrime D m q))
        (IsScalarTower.toAlgHom A (L.geometricDilatationStage D m).carrier
          (Localization.AtPrime (L.specialPrime D m q))) b).snd := by
  change (L.integralLocalizedDualCoordinates D m ell
    (Localization.AtPrime (L.specialPrime D m q))
    (L.specialPrime D m q).primeCompl
    (algebraMap (L.geometricDilatationStage D m).carrier
      (Localization.AtPrime (L.specialPrime D m q)) b)).snd = _
  rw [L.integralLocalizedDualCoordinates_coefficient D m ell
    (Localization.AtPrime (L.specialPrime D m q))
    (L.specialPrime D m q).primeCompl]

/-- The whole natural-point matrix satisfies D_R(g)=g*X_ell at the same prime. -/
theorem specialTangentDerivation_matrix :
    (fun i j => L.specialTangentDerivation D m q ell
      (algebraMap (L.geometricDilatationStage D m).carrier
        (Localization.AtPrime (L.specialPrime D m q))
        ((L.universalPoint D m).matrix i j))) =
      ((L.universalPoint D m).matrix.map
        (algebraMap (L.geometricDilatationStage D m).carrier
          (Localization.AtPrime (L.specialPrime D m q)))) *
      ((L.identityDualMatrix D m ell).map
        (algebraMap A (Localization.AtPrime (L.specialPrime D m q)))) :=
  L.integralLocalizedTangentDerivation_matrix D m ell
    (Localization.AtPrime (L.specialPrime D m q))
    (L.specialPrime D m q).primeCompl

/-- The derivation kills every A coefficient. -/
theorem specialTangentDerivation_algebraMap (a : A) :
    L.specialTangentDerivation D m q ell
      (algebraMap A (Localization.AtPrime (L.specialPrime D m q)) a) = 0 :=
  (L.specialTangentDerivation D m q ell).map_algebraMap a

/-- In particular the same uniformizer has derivative zero. -/
theorem specialTangentDerivation_uniformizer :
    L.specialTangentDerivation D m q ell
      (algebraMap A (Localization.AtPrime (L.specialPrime D m q)) D.uniformizer) = 0 :=
  L.specialTangentDerivation_algebraMap D m q ell D.uniformizer
end LocalDensityMass.BasedLattice
