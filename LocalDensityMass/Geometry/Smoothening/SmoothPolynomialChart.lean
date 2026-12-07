import LocalDensityMass.Geometry.Smoothening.CotangentKrullBound
import LocalDensityMass.Foundations.CotangentTheory.LocalConormalCoordinates
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Smooth.Flat

/-! Standard polynomial charts for the lower bound on local dimension.
The coordinate map is proved etale/flat from differential bases and
Jacobi--Zariski, rather than supplied as a flatness or dimension certificate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SmoothPolynomialChart
universe u v w t z
variable {K : Type u} {P : Type v} {S : Type w} [CommRing K] [CommRing P] [CommRing S]
  [Algebra K P] [Algebra K S] [Algebra P S] [IsScalarTower K P S]

/-- A bijective literal differential base-change map and genuine smoothness
over K force relative formal etaleness over P. -/
theorem formallyEtale_of_bijective [Algebra.FormallySmooth K S]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange K P S)) :
    Algebra.FormallyEtale P S := by
  have hΩ (x : Ω[S⁄P]) : x = 0 := by
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective K P S x
    exact (KaehlerDifferential.exact_mapBaseChange_map K P S y).mpr (h.2 y)
  have hH (x : Algebra.H1Cotangent P S) : x = 0 := by
    have hδ : Algebra.H1Cotangent.δ K P S x = 0 := h.1 (by
      simpa only [map_zero] using
        (Algebra.H1Cotangent.exact_δ_mapBaseChange K P S _).mpr ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := (Algebra.H1Cotangent.exact_map_δ K P S x).mp hδ
    have hy0 : y = 0 := Subsingleton.elim _ _
    rw [hy0, map_zero] at hy
    exact hy.symm
  exact ⟨⟨fun x y => (hΩ x).trans (hΩ y).symm⟩,
    ⟨fun x y => (hH x).trans (hH y).symm⟩⟩

variable {ι : Type t}

/-- The coordinate algebra is the polynomial evaluation map. -/
def coordinateAlgebra (a : ι → S) : Algebra (MvPolynomial ι K) S :=
  (MvPolynomial.aeval a).toAlgebra

/-- This scalar tower is proved from the evaluation map. -/
def coordinateTower (a : ι → S) :
    letI := coordinateAlgebra (K := K) a
    IsScalarTower K (MvPolynomial ι K) S := by
  letI := coordinateAlgebra (K := K) a
  exact IsScalarTower.of_algHom (MvPolynomial.aeval a)

/-- The polynomial differential basis maps to the coordinate basis. -/
theorem coordinateDifferential_bijective (a : ι → S)
    (b : Module.Basis ι S Ω[S⁄K]) (hb : ∀ i, b i = KaehlerDifferential.D K S (a i)) :
    letI := coordinateAlgebra (K := K) a
    letI := coordinateTower (K := K) a
    Function.Bijective (KaehlerDifferential.mapBaseChange K (MvPolynomial ι K) S) := by
  letI := coordinateAlgebra (K := K) a
  letI := coordinateTower (K := K) a
  let c := (KaehlerDifferential.mvPolynomialBasis K ι).baseChange S
  apply LocalConormalCoordinates.bijective_of_basis c b
  intro i
  simp only [c, Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  rw [KaehlerDifferential.map_D]
  change KaehlerDifferential.D K S ((MvPolynomial.aeval a : MvPolynomial ι K →ₐ[K] S) (MvPolynomial.X i)) = b i
  rw [MvPolynomial.aeval_X]
  exact (hb i).symm

/-- Finite polynomial coordinates whose differentials are a basis give
an etale map. All scalar structures are induced by evaluation. -/
theorem coordinate_etale [Finite ι] [Algebra.Smooth K S] (a : ι → S)
    (b : Module.Basis ι S Ω[S⁄K]) (hb : ∀ i, b i = KaehlerDifferential.D K S (a i)) :
    letI := coordinateAlgebra (K := K) a
    letI := coordinateTower (K := K) a
    Algebra.Etale (MvPolynomial ι K) S := by
  letI := coordinateAlgebra (K := K) a
  letI := coordinateTower (K := K) a
  letI : Algebra.FinitePresentation (MvPolynomial ι K) S :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation K (MvPolynomial ι K) S
  letI : Algebra.FormallyEtale (MvPolynomial ι K) S :=
    formallyEtale_of_bijective (K := K) (coordinateDifferential_bijective a b hb)
  exact {}

/-- Flatness is a consequence of the proved coordinate etaleness. -/
theorem coordinate_flat [Finite ι] [Algebra.Smooth K S] (a : ι → S)
    (b : Module.Basis ι S Ω[S⁄K]) (hb : ∀ i, b i = KaehlerDifferential.D K S (a i)) :
    letI := coordinateAlgebra (K := K) a
    letI := coordinateTower (K := K) a
    Module.Flat (MvPolynomial ι K) S := by
  letI := coordinateAlgebra (K := K) a
  letI := coordinateTower (K := K) a
  letI := coordinate_etale a b hb
  infer_instance

variable {σ : Type z} [Finite ι] [Finite σ]
variable (Q : Algebra.SubmersivePresentation K S ι σ)

abbrev FreeIndex := ((Set.range Q.map)ᶜ : Set ι)

def freeCoordinates : FreeIndex Q → S := fun i => Q.val i

/-- Every genuine finite submersive presentation constructs its etale
polynomial chart in the complementary coordinates. -/
theorem submersive_etale :
    letI := coordinateAlgebra (K := K) (freeCoordinates Q)
    letI := coordinateTower (K := K) (freeCoordinates Q)
    Algebra.Etale (MvPolynomial (FreeIndex Q) K) S := by
  classical
  letI := Q.isStandardSmooth
  exact coordinate_etale (freeCoordinates Q) Q.basisKaehler Q.basisKaehler_apply

/-- Presentation data supply flatness, without a flat chart input. -/
theorem submersive_flat :
    letI := coordinateAlgebra (K := K) (freeCoordinates Q)
    letI := coordinateTower (K := K) (freeCoordinates Q)
    Module.Flat (MvPolynomial (FreeIndex Q) K) S := by
  classical
  letI := Q.isStandardSmooth
  exact coordinate_flat (freeCoordinates Q) Q.basisKaehler Q.basisKaehler_apply
end LocalDensityMass.SmoothPolynomialChart

namespace LocalDensityMass.SmoothPointPolynomialChart
open AffineEtaleReduction SmoothPolynomialChart
universe u
variable {K S : Type u} [Field K] [CommRing S] [Algebra K S]

/-- The counit extends across the selected principal open. -/
def awayCounit (ε : S →ₐ[K] K) (f : S) (hf : ε f ≠ 0) :
    Localization.Away f →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := ε) (by
    rintro ⟨_, n, rfl⟩
    change IsUnit (ε (f ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hf).pow n)

/-- The entire principal-open counit equation, with no alternate point. -/
theorem awayCounit_comp (ε : S →ₐ[K] K) (f : S) (hf : ε f ≠ 0) :
    (awayCounit ε f hf).comp (IsScalarTower.toAlgHom K S (Localization.Away f)) = ε := by
  ext r
  exact IsLocalization.lift_eq _ _

/-- A constructed principal neighborhood with a finite etale/flat
polynomial coordinate map, whose number of variables is the point rank. -/
def HasFlatPolynomialChart (ε : S →ₐ[K] K) : Prop :=
  ∃ f : S, ε f ≠ 0 ∧ ∃ (ι : Type) (_ : Finite ι) (a : ι → Localization.Away f),
    Nat.card ι = Module.finrank K (IdentityDifferential.Module S ε) ∧
    (letI := coordinateAlgebra (K := K) a
     letI := coordinateTower (K := K) a
     Algebra.Etale (MvPolynomial ι K) (Localization.Away f) ∧
       Module.Flat (MvPolynomial ι K) (Localization.Away f))

/-- Smoothness itself constructs the chart and its point-rank count. -/
theorem hasFlatPolynomialChart [Algebra.Smooth K S] (ε : S →ₐ[K] K) :
    HasFlatPolynomialChart ε := by
  classical
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K
    (RationalIdentity.pointIdeal ε)
  change ε f ≠ 0 at hf
  let U := Localization.Away f
  let η : U →ₐ[K] K := awayCounit ε f hf
  letI : Algebra.IsStandardSmooth K U := hstd
  obtain ⟨ι, σ, hσ, hι, ⟨Q⟩⟩ := hstd.out
  letI : Finite ι := hι
  letI : Finite σ := hσ
  let J := FreeIndex Q
  letI : Fintype J := Fintype.ofFinite J
  have hcount : Nat.card J = Module.finrank K (IdentityDifferential.Module U η) := by
    letI : Algebra U K := η.toAlgebra
    change Nat.card J = Module.finrank K (K ⊗[U] Ω[U⁄K])
    simpa only [Nat.card_eq_fintype_card] using
      (Module.finrank_eq_card_basis (Q.basisKaehler.baseChange K)).symm
  let e := IdentityDifferential.etaleCotangentEquiv S ε η (awayCounit_comp ε f hf)
  refine ⟨f, hf, J, inferInstance, freeCoordinates Q, hcount.trans e.finrank_eq, ?_⟩
  exact ⟨submersive_etale Q, submersive_flat Q⟩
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

/-- Same generic smoothness, with left E tensors. -/
theorem geometricDilatationSource_genericFieldAlgebra_smooth (m : ℕ) :
    Algebra.Smooth E (E ⊗[A] (L.geometricDilatationStage D m).carrier) := by
  let S := (L.geometricDilatationStage D m).carrier
  letI : Algebra F (S ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra.Smooth F (S ⊗[A] F) := L.geometricDilatationStage_genericAlgebra_smooth D m
  letI : Algebra.Smooth F (F ⊗[A] S) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.commRight A F S).symm
  letI : Algebra.Smooth E (E ⊗[F] (F ⊗[A] S)) := inferInstance
  exact Algebra.Smooth.of_equiv (Algebra.TensorProduct.cancelBaseChange A F E E S)

/-- Every generic field point has a constructed finite flat/etale
polynomial neighborhood. No chart, regularity or dimension certificate is supplied. -/
theorem geometricDilatationSource_genericPoint_hasFlatPolynomialChart (m : ℕ)
    (x : affine (A := A) E ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    SmoothPointPolynomialChart.HasFlatPolynomialChart
      (pointEvaluation (L.geometricDilatationStage D m).carrier x) := by
  letI := L.geometricDilatationSource_genericFieldAlgebra_smooth D (E := E) m
  exact SmoothPointPolynomialChart.hasFlatPolynomialChart _

/-- The generic point neighborhood has exactly the source number of
polynomial variables, including n=0,1. This is not a local dimension equality. -/
theorem geometricDilatationSource_genericPoint_polynomialChart (m : ℕ)
    (x : affine (A := A) E ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    ∃ f : E ⊗[A] (L.geometricDilatationStage D m).carrier,
      pointEvaluation (L.geometricDilatationStage D m).carrier x f ≠ 0 ∧
      ∃ (ι : Type) (_ : Finite ι) (a : ι → Localization.Away f),
        Nat.card ι = n * (n - 1) / 2 ∧
        (letI := SmoothPolynomialChart.coordinateAlgebra (K := E) a
         letI := SmoothPolynomialChart.coordinateTower (K := E) a
         Algebra.Etale (MvPolynomial ι E) (Localization.Away f) ∧
           Module.Flat (MvPolynomial ι E) (Localization.Away f)) := by
  obtain ⟨f, hf, ι, hι, a, hr, hchart⟩ :=
    L.geometricDilatationSource_genericPoint_hasFlatPolynomialChart D m x
  exact ⟨f, hf, ι, hι, a,
    hr.trans (L.geometricDilatationSource_genericPointCotangent_finrank D m x), hchart⟩
end LocalDensityMass.BasedLattice
