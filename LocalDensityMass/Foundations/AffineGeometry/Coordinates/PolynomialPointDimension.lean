import LocalDensityMass.Foundations.FlatDescent.FlatPointDimension
import LocalDensityMass.Geometry.Smoothening.CotangentKrullBound
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Dimension at a rational point of affine space, as used in the smooth chart argument.
Induction uses counit kernels and polynomial prime heights, not a supplied
regularity or dimension certificate. -/
noncomputable section
namespace LocalDensityMass.RationalIdentity
universe u
variable {K : Type u} [Field K]

/-- Every rational polynomial counit kernel has height equal to its variable count. -/
theorem polynomial_pointIdeal_height {ι : Type} [Finite ι]
    (ε : MvPolynomial ι K →ₐ[K] K) : (pointIdeal ε).height = Nat.card ι := by
  classical
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let e' := MvPolynomial.renameEquiv K e
    have h := ih (ε.comp e'.toAlgHom)
    have hh : (pointIdeal (ε.comp e'.toAlgHom)).height = (pointIdeal ε).height :=
      e'.toRingEquiv.height_comap (pointIdeal ε)
    exact hh.symm.trans (h.trans (by rw [Nat.card_congr e]))
  | h_empty =>
    have he : ε = (MvPolynomial.isEmptyAlgEquiv K _).toAlgHom := by
      ext i
      exact isEmptyElim i
    have hk : pointIdeal ε = ⊥ := by
      rw [he]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (MvPolynomial.isEmptyAlgEquiv K _).injective
    simp [hk]
  | @h_option α hα ih =>
    let e : MvPolynomial (Option α) K ≃ₐ[K] Polynomial (MvPolynomial α K) :=
      MvPolynomial.optionEquivLeft K α
    let η := ε.comp e.symm.toAlgHom
    let ν : MvPolynomial α K →ₐ[K] K :=
      η.comp (IsScalarTower.toAlgHom K (MvPolynomial α K) (Polynomial (MvPolynomial α K)))
    letI : (pointIdeal η).IsMaximal := pointIdeal_maximal η
    letI : (pointIdeal η).LiesOver (pointIdeal ν) := ⟨rfl⟩
    have hh := Polynomial.height_eq_height_add_one (pointIdeal ν) (pointIdeal η)
    have he : (pointIdeal η).height = (pointIdeal ε).height :=
      e.symm.toRingEquiv.height_comap (pointIdeal ε)
    calc
      (pointIdeal ε).height = (pointIdeal η).height := he.symm
      _ = (pointIdeal ν).height + 1 := hh
      _ = Nat.card (Option α) := by rw [ih ν]; simp

/-- The same polynomial counit-kernel local ring has the counted dimension. -/
theorem polynomial_point_krullDim {ι : Type} [Finite ι]
    (ε : MvPolynomial ι K →ₐ[K] K) :
    ringKrullDim (PointRing ε) = (Nat.card ι : WithBot ENat) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (pointIdeal ε) (PointRing ε),
    polynomial_pointIdeal_height]
  simp

end LocalDensityMass.RationalIdentity

namespace LocalDensityMass.SmoothPointPolynomialChart
open RationalIdentity AffineEtaleReduction
universe u
variable {K S : Type u} [Field K] [CommRing S] [Algebra K S] [Algebra.Smooth K S]

/-- Smoothness constructs the chart and its flat local prime-chain lower bound. -/
theorem identityRank_le_point_krullDim (ε : S →ₐ[K] K) :
    (Module.finrank K (IdentityDifferential.Module S ε) : WithBot ENat) ≤
      ringKrullDim (PointRing ε) := by
  obtain ⟨r, hr, ι, hι, a, hcount, hle⟩ := exists_polynomialPoint_krullDim_le ε
  letI : Finite ι := hι
  rw [polynomial_point_krullDim, hcount] at hle
  exact hle

/-- The rational-point local dimension equals its cotangent rank. -/
theorem point_krullDim_eq_identityRank (ε : S →ₐ[K] K) :
    ringKrullDim (PointRing ε) =
      (Module.finrank K (IdentityDifferential.Module S ε) : WithBot ENat) :=
  le_antisymm (point_krullDim_le_identityRank ε) (identityRank_le_point_krullDim ε)
end LocalDensityMass.SmoothPointPolynomialChart

open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable {E : Type u} [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]

/-- Every generic further-field point has local dimension n(n-1)/2.
This is not yet global generic purity or smooth-DVR special-fibre dimension. -/
theorem geometricDilatationSource_genericPoint_localKrullDim (m : ℕ)
    (x : affine (A := A) E ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    ringKrullDim (RationalIdentity.PointRing
      (pointEvaluation (L.geometricDilatationStage D m).carrier x)) =
        ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  letI := L.geometricDilatationSource_genericFieldAlgebra_smooth D (E := E) m
  rw [SmoothPointPolynomialChart.point_krullDim_eq_identityRank,
    L.geometricDilatationSource_genericPointCotangent_finrank D m x]
end LocalDensityMass.BasedLattice
