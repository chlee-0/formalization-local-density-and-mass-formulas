import LocalDensityMass.Foundations.AffineGeometry.Morphisms.LocalArtinianDualQuotient
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.Algebra.Algebra.Pi

/-! Joint localization detection precedes the reduced Artinian product theorem.
All products and quotient maps use the same coefficient algebra. -/
noncomputable section
namespace LocalDensityMass.FiniteArtinianSplitDual
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

/-- The maximal localization maps jointly detect zero,including the zero ring. -/
theorem joint_detection (x : R)
    (h : ∀ p : MaximalSpectrum R, algebraMap R (Localization.AtPrime p.asIdeal) x = 0) :
    x = 0 := by
  apply eq_zero_of_localization
  intro I hI
  exact h ⟨I,hI⟩

/-- The checked local field equivalences kill every nilpotent before any product theorem. -/
theorem reduced (h : FiniteArtinianLocalFields.localFields (K := K) (R := R)) :
    IsReduced R := by
  constructor
  intro x hx
  apply joint_detection x
  intro p
  obtain ⟨e⟩ := h p
  apply e.injective
  rw [map_zero]
  exact ((hx.map (algebraMap R (Localization.AtPrime p.asIdeal))).map e.toRingHom).eq_zero

variable [Module.Finite K R] [IsAlgClosed K]

/-- The finite residue extension over an algebraically closed field is K. -/
def residueEquiv (p : MaximalSpectrum R) : (R ⧸ p.asIdeal) ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ p.asIdeal))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K))).symm

/-- The residue equivalence respects the scalar map. -/
theorem residueEquiv_algebraMap (p : MaximalSpectrum R) (a : K) :
    residueEquiv (K := K) p (algebraMap K (R ⧸ p.asIdeal) a) = a := by
  exact (residueEquiv (K := K) p).commutes a

/-- After deriving reducedness, the Artinian product is a K-algebra equivalence. -/
def productEquiv (h : FiniteArtinianLocalFields.localFields (K := K) (R := R)) :
    R ≃ₐ[K] (MaximalSpectrum R → K) := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  letI : IsReduced R := reduced h
  exact ((IsArtinianRing.equivPi R).restrictScalars K).trans
    (AlgEquiv.piCongrRight fun p => residueEquiv (K := K) p)

/-- Every product coordinate is the maximal-ideal quotient followed by its K-equivalence. -/
theorem productEquiv_apply
    (h : FiniteArtinianLocalFields.localFields (K := K) (R := R))
    (x : R) (p : MaximalSpectrum R) :
    productEquiv h x p = residueEquiv (K := K) p (Ideal.Quotient.mk p.asIdeal x) := by
  rfl

/-- The product inverse recovers every element of the base ring. -/
theorem productEquiv_left_inv
    (h : FiniteArtinianLocalFields.localFields (K := K) (R := R)) (x : R) :
    (productEquiv h).symm (productEquiv h x) = x :=
  (productEquiv h).symm_apply_apply x

/-- Every product coordinate family is recovered by the inverse. -/
theorem productEquiv_right_inv
    (h : FiniteArtinianLocalFields.localFields (K := K) (R := R))
    (a : MaximalSpectrum R → K) : productEquiv h ((productEquiv h).symm a) = a :=
  (productEquiv h).apply_symm_apply a

/-- Transparent output:reducedness,a finite index, and the whole algebra equivalence. -/
def splitDual : Prop :=
  IsReduced R ∧ Finite (MaximalSpectrum R) ∧
    ∃ e : R ≃ₐ[K] (MaximalSpectrum R → K),
      ∀ x p, e x p = residueEquiv (K := K) p (Ideal.Quotient.mk p.asIdeal x)

/-- Local conclusions produce the finite product, without a supplied reducedness certificate. -/
theorem splitDual_proved
    (h : FiniteArtinianLocalFields.localFields (K := K) (R := R)) :
    splitDual (K := K) (R := R) := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  exact ⟨reduced h,inferInstance,productEquiv h,productEquiv_apply h⟩

end LocalDensityMass.FiniteArtinianSplitDual
