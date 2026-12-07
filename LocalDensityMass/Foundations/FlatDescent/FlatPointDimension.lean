import LocalDensityMass.Geometry.Smoothening.SmoothPolynomialChart
import LocalDensityMass.Foundations.AffineGeometry.Points.IdentityPointLocalization
import Mathlib.RingTheory.RingHom.Flat

/-! Local polynomial charts for dimension comparison. Flat going-down transfers
prime chains; principal-open comparisons preserve the whole counit.
No numerical polynomial-local dimension or regularity is assumed here. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FlatPointDimension
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Faithful flatness lifts every finite prime chain, hence bounds Krull dimension. -/
theorem krullDim_le_of_faithfullyFlat [Module.FaithfullyFlat R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
  rw [Order.krullDim]
  apply iSup_le
  intro l
  obtain ⟨P, hP⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := R) (B := S) l.last
  letI : P.asIdeal.LiesOver l.last.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hP).symm⟩
  obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P.asIdeal
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

omit [Algebra R S] in
/-- A genuine flat local map supplies faithful flatness internally. -/
theorem krullDim_le_of_flat_local [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) (hflat : f.Flat) [IsLocalHom f] :
    ringKrullDim R ≤ ringKrullDim S := by
  letI : Algebra R S := f.toAlgebra
  letI : Module.Flat R S := hflat
  letI : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  letI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact krullDim_le_of_faithfullyFlat
end LocalDensityMass.FlatPointDimension

namespace LocalDensityMass.RationalIdentity
universe u
variable {K R S : Type u} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S]
variable (ε : R →ₐ[K] K) (η : S →ₐ[K] K) (f : R →ₐ[K] S) (hf : η.comp f = ε)

/-- The same localized comparison is local. -/
theorem comparison_isLocalHom : IsLocalHom (comparison ε η f hf).toRingHom :=
  Localization.isLocalHom_localRingHom (pointIdeal ε) (pointIdeal η) f.toRingHom
    (pointIdeal_comap ε η f hf)

/-- Flatness of the map localizes at its compatible counit kernels. -/
theorem comparison_flat (hflat : f.toRingHom.Flat) :
    (comparison ε η f hf).toRingHom.Flat :=
  hflat.localRingHom (pointIdeal η) (pointIdeal ε) (pointIdeal_comap ε η f hf)

include hf in
/-- Prime chains lift through the same point-local comparison, without a rank input. -/
theorem comparison_krullDim_le (hflat : f.toRingHom.Flat) :
    ringKrullDim (PointRing ε) ≤ ringKrullDim (PointRing η) := by
  letI := comparison_isLocalHom ε η f hf
  exact FlatPointDimension.krullDim_le_of_flat_local (comparison ε η f hf).toRingHom
    (comparison_flat ε η f hf hflat)

/-- Over a field, the special maximal-ideal preimage is exactly the rational kernel. -/
theorem special_pointIdeal_eq (ε : R →ₐ[K] K) :
    SpecialIdentity.pointIdeal ε = pointIdeal ε := by
  ext x
  change ε x ∈ IsLocalRing.maximalIdeal K ↔ ε x = 0
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- The canonical localization equivalence uses the same ideal, not a new point. -/
def specialPointEquiv (ε : R →ₐ[K] K) :
    PointRing ε ≃ₐ[K] SpecialIdentity.PointRing ε := by
  letI : IsLocalization (pointIdeal ε).primeCompl (SpecialIdentity.PointRing ε) := by
    have h : (pointIdeal ε).primeCompl = (SpecialIdentity.pointIdeal ε).primeCompl := by
      congr 1
      exact (special_pointIdeal_eq ε).symm
    rw [h]
    infer_instance
  exact (IsLocalization.algEquiv (pointIdeal ε).primeCompl
    (PointRing ε) (SpecialIdentity.PointRing ε)).restrictScalars K

@[simp] theorem specialPointEquiv_coefficient (ε : R →ₐ[K] K) (r : R) :
    specialPointEquiv ε (algebraMap R (PointRing ε) r) =
      algebraMap R (SpecialIdentity.PointRing ε) r := by
  letI : IsLocalization (pointIdeal ε).primeCompl (SpecialIdentity.PointRing ε) := by
    have h : (pointIdeal ε).primeCompl = (SpecialIdentity.pointIdeal ε).primeCompl := by
      congr 1
      exact (special_pointIdeal_eq ε).symm
    rw [h]
    infer_instance
  exact (IsLocalization.algEquiv (pointIdeal ε).primeCompl
    (PointRing ε) (SpecialIdentity.PointRing ε)).commutes r

/-- The field-specialization comparison retains the entire counit. -/
theorem specialPointEquiv_point (ε : R →ₐ[K] K) :
    (SpecialIdentity.localCounit ε).comp (specialPointEquiv ε).toAlgHom = localCounit ε := by
  apply IsLocalization.algHom_ext (W := (pointIdeal ε).primeCompl)
  ext r
  change SpecialIdentity.localCounit ε (specialPointEquiv ε (algebraMap R _ r)) =
    localCounit ε (algebraMap R _ r)
  rw [specialPointEquiv_coefficient, SpecialIdentity.localCounit_algebraMap, localCounit_algebraMap]

variable (r : R) (hr : IsUnit (ε r)) (ν : Localization.Away r →ₐ[K] K)
  (hν : ν.comp (IsScalarTower.toAlgHom K R (Localization.Away r)) = ε)

/-- Reuse the proved principal-open comparison through the exact field comparison. -/
def awayPointEquiv : PointRing ε ≃ₐ[K] PointRing ν :=
  (specialPointEquiv ε).trans
    ((SpecialIdentity.awayPointEquiv ε r hr ν hν).trans (specialPointEquiv ν).symm)

@[simp] theorem awayPointEquiv_coefficient (x : R) :
    awayPointEquiv ε r hr ν hν (algebraMap R (PointRing ε) x) =
      algebraMap (Localization.Away r) (PointRing ν)
        (algebraMap R (Localization.Away r) x) := by
  apply (specialPointEquiv ν).injective
  simp only [awayPointEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    specialPointEquiv_coefficient, SpecialIdentity.awayPointEquiv_coefficient]

/-- The principal-open equivalence is the rational comparison on all elements. -/
theorem awayPointEquiv_toAlgHom : (awayPointEquiv ε r hr ν hν).toAlgHom =
    comparison ε ν (IsScalarTower.toAlgHom K R (Localization.Away r)) hν := by
  apply IsLocalization.algHom_ext (W := (pointIdeal ε).primeCompl)
  ext x
  exact (awayPointEquiv_coefficient ε r hr ν hν x).trans
    (comparison_algebraMap ε ν _ hν x).symm

/-- The entire point equation survives both localization transports. -/
theorem awayPointEquiv_point :
    (localCounit ν).comp (awayPointEquiv ε r hr ν hν).toAlgHom = localCounit ε := by
  rw [awayPointEquiv_toAlgHom]
  exact comparison_point ε ν _ hν
end LocalDensityMass.RationalIdentity

namespace LocalDensityMass.SmoothPointPolynomialChart
open SmoothPolynomialChart RationalIdentity
universe u
variable {K S : Type u} [Field K] [CommRing S] [Algebra K S]
variable (ε : S →ₐ[K] K) (r : S) (hr : ε r ≠ 0) {ι : Type}
  (a : ι → Localization.Away r)

/-- The polynomial point is induced by the chart coordinates and counit. -/
def polynomialCounit : MvPolynomial ι K →ₐ[K] K :=
  (awayCounit ε r hr).comp (MvPolynomial.aeval a)

/-- The chart comparison followed by the inverse principal-open comparison. -/
def localPolynomialMap : PointRing (polynomialCounit ε r hr a) →ₐ[K] PointRing ε :=
  ((awayPointEquiv ε r (isUnit_iff_ne_zero.mpr hr) (awayCounit ε r hr)
    (awayCounit_comp ε r hr)).symm.toAlgHom).comp
      (comparison (polynomialCounit ε r hr a) (awayCounit ε r hr)
        (MvPolynomial.aeval a) rfl)

/-- Every polynomial coefficient is evaluated in the same point ring. -/
theorem localPolynomialMap_coefficient (p : MvPolynomial ι K) :
    localPolynomialMap ε r hr a (algebraMap _ _ p) =
      (awayPointEquiv ε r (isUnit_iff_ne_zero.mpr hr) (awayCounit ε r hr)
        (awayCounit_comp ε r hr)).symm
          (algebraMap (Localization.Away r) _ ((MvPolynomial.aeval a) p)) := by
  exact congrArg
    (fun z : PointRing (awayCounit ε r hr) =>
      (awayPointEquiv ε r (isUnit_iff_ne_zero.mpr hr) (awayCounit ε r hr)
        (awayCounit_comp ε r hr)).symm z)
    (comparison_algebraMap (polynomialCounit ε r hr a) (awayCounit ε r hr)
      (MvPolynomial.aeval a) rfl p)

/-- The polynomial chart retains the whole base-field valued local counit. -/
theorem localPolynomialMap_point :
    (localCounit ε).comp (localPolynomialMap ε r hr a) =
      localCounit (polynomialCounit ε r hr a) := by
  let e := awayPointEquiv ε r (isUnit_iff_ne_zero.mpr hr) (awayCounit ε r hr)
    (awayCounit_comp ε r hr)
  have h : (localCounit (awayCounit ε r hr)).comp e.toAlgHom = localCounit ε :=
    awayPointEquiv_point ε r (isUnit_iff_ne_zero.mpr hr)
      (awayCounit ε r hr) (awayCounit_comp ε r hr)
  have hi : (localCounit ε).comp e.symm.toAlgHom = localCounit (awayCounit ε r hr) := by
    apply AlgHom.ext
    intro x
    have hx := DFunLike.congr_fun h (e.symm x)
    change localCounit (awayCounit ε r hr) (e (e.symm x)) = localCounit ε (e.symm x) at hx
    rw [e.apply_symm_apply] at hx
    exact hx.symm
  change ((localCounit ε).comp e.symm.toAlgHom).comp
    (comparison (polynomialCounit ε r hr a) (awayCounit ε r hr) (MvPolynomial.aeval a) rfl) = _
  rw [hi]
  exact comparison_point (polynomialCounit ε r hr a) (awayCounit ε r hr)
    (MvPolynomial.aeval a) rfl

/-- Chart flatness transfers a polynomial local prime chain into the base ring. -/
theorem polynomialPoint_krullDim_le
    (hflat : (MvPolynomial.aeval a : MvPolynomial ι K →ₐ[K] Localization.Away r).toRingHom.Flat) :
    ringKrullDim (PointRing (polynomialCounit ε r hr a)) ≤ ringKrullDim (PointRing ε) := by
  have h := comparison_krullDim_le (polynomialCounit ε r hr a) (awayCounit ε r hr)
    (MvPolynomial.aeval a) rfl hflat
  exact h.trans (le_of_eq (ringKrullDim_eq_of_ringEquiv
    (awayPointEquiv ε r (isUnit_iff_ne_zero.mpr hr) (awayCounit ε r hr)
      (awayCounit_comp ε r hr)).symm.toRingEquiv))

/-- Genuine smoothness constructs a counted polynomial LOCAL dimension comparison.
The numerical dimension of the polynomial local ring is a remaining obligation. -/
theorem exists_polynomialPoint_krullDim_le [Algebra.Smooth K S] :
    ∃ (r : S) (hr : ε r ≠ 0) (ι : Type) (_ : Finite ι) (a : ι → Localization.Away r),
      Nat.card ι = Module.finrank K (AffineEtaleReduction.IdentityDifferential.Module S ε) ∧
      ringKrullDim (PointRing (polynomialCounit ε r hr a)) ≤ ringKrullDim (PointRing ε) := by
  obtain ⟨r, hr, ι, hι, a, hcount, he, hflat⟩ := hasFlatPolynomialChart ε
  letI := coordinateAlgebra (K := K) a
  letI := coordinateTower (K := K) a
  have h : (MvPolynomial.aeval a : MvPolynomial ι K →ₐ[K] Localization.Away r).toRingHom.Flat := hflat
  exact ⟨r, hr, ι, hι, a, hcount, polynomialPoint_krullDim_le ε r hr a h⟩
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

/-- Every generic field point admits its counted polynomial local
comparison. No polynomial dimension or lower-bound certificate is supplied. -/
theorem geometricDilatationSource_genericPoint_polynomialLocalComparison (m : ℕ)
    (x : affine (A := A) E ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    let S := E ⊗[A] (L.geometricDilatationStage D m).carrier
    let ε := pointEvaluation (L.geometricDilatationStage D m).carrier x
    ∃ (r : S) (hr : ε r ≠ 0) (ι : Type) (_ : Finite ι) (a : ι → Localization.Away r),
      Nat.card ι = n * (n - 1) / 2 ∧
      ringKrullDim (RationalIdentity.PointRing
        (SmoothPointPolynomialChart.polynomialCounit ε r hr a)) ≤
          ringKrullDim (RationalIdentity.PointRing ε) := by
  letI := L.geometricDilatationSource_genericFieldAlgebra_smooth D (E := E) m
  obtain ⟨r, hr, ι, hι, a, hcount, hle⟩ :=
    SmoothPointPolynomialChart.exists_polynomialPoint_krullDim_le
      (pointEvaluation (L.geometricDilatationStage D m).carrier x)
  exact ⟨r, hr, ι, hι, a,
    hcount.trans (L.geometricDilatationSource_genericPointCotangent_finrank D m x), hle⟩
end LocalDensityMass.BasedLattice
