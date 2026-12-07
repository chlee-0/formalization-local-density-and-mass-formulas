import LocalDensityMass.Geometry.Residual.ResidualQuotientCounit
import LocalDensityMass.Geometry.Residual.ResidualQuadraticCotangent
import LocalDensityMass.Geometry.Smoothening.OddFixedCotangent
import LocalDensityMass.Geometry.Residual.EvenResidualCotangentRank
import LocalDensityMass.Geometry.Smoothening.OddFixedCotangentRank

/-! Exact receiving-valued derivations for the same reduced factors. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

/-- Private compatibility comparison for the -precomposition API.
Both coordinate-ring actions on K are explicit counits. -/
private def counitDerivationEquiv {k R S K : Type u}
    [CommRing k] [CommRing R] [CommRing S] [CommRing K]
    [Algebra k R] [Algebra k S] [Algebra k K]
    (e : R ≃ₐ[k] S) (εR : R →ₐ[k] K) (εS : S →ₐ[k] K)
    (he : εS.comp e.toAlgHom = εR) :
    letI : Algebra R K := εR.toAlgebra
    letI : Algebra S K := εS.toAlgebra
    Derivation k S K ≃ₗ[K] Derivation k R K := by
  letI : Algebra R K := εR.toAlgebra
  letI : Algebra S K := εS.toAlgebra
  letI : IsScalarTower k R K :=
    IsScalarTower.of_algebraMap_eq (fun a => (εR.commutes a).symm)
  letI : IsScalarTower k S K :=
    IsScalarTower.of_algebraMap_eq (fun a => (εS.commutes a).symm)
  let f : Derivation k S K →ₗ[K] Derivation k R K := by
    letI : Algebra R S := e.toAlgHom.toAlgebra
    letI : IsScalarTower k R S :=
      IsScalarTower.of_algebraMap_eq (fun a => (e.commutes a).symm)
    letI : IsScalarTower R S K :=
      IsScalarTower.of_algebraMap_eq (fun r => (AlgHom.congr_fun he r).symm)
    refine { toFun := fun d => d.compAlgebraMap R, map_add' := ?_, map_smul' := ?_ }
    · intro d d'; apply Derivation.ext; intro r; rfl
    · intro c d; apply Derivation.ext; intro r; rfl
  have he' : εR.comp e.symm.toAlgHom = εS := by
    apply AlgHom.ext
    intro s
    exact (AlgHom.congr_fun he (e.symm s)).symm.trans
      (congrArg εS (e.apply_symm_apply s))
  let g : Derivation k R K →ₗ[K] Derivation k S K := by
    letI : Algebra S R := e.symm.toAlgHom.toAlgebra
    letI : IsScalarTower k S R :=
      IsScalarTower.of_algebraMap_eq (fun a => (e.symm.commutes a).symm)
    letI : IsScalarTower S R K :=
      IsScalarTower.of_algebraMap_eq (fun s => (AlgHom.congr_fun he' s).symm)
    refine { toFun := fun d => d.compAlgebraMap S, map_add' := ?_, map_smul' := ?_ }
    · intro d d'; apply Derivation.ext; intro s; rfl
    · intro c d; apply Derivation.ext; intro s; rfl
  refine { f with invFun := g, left_inv := ?_, right_inv := ?_ }
  · intro d
    apply Derivation.ext
    intro s
    change d (e (e.symm s)) = d s
    exact congrArg d (e.apply_symm_apply s)
  · intro d
    apply Derivation.ext
    intro r
    change d (e.symm (e r)) = d r
    exact congrArg d (e.symm_apply_apply r)


/-- Private model comparison: Kähler base-change duality with explicit counit. -/
private def counitCotangentDerivationEquiv {k R K : Type u}
    [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra k K]
    (ε : R →ₐ[k] K) :
    letI : Algebra R K := ε.toAlgebra
    ((K ⊗[R] Ω[R⁄k]) →ₗ[K] K) ≃ₗ[K] Derivation k R K := by
  letI : Algebra R K := ε.toAlgebra
  letI : IsScalarTower k R K :=
    IsScalarTower.of_algebraMap_eq (fun a => (ε.commutes a).symm)
  let t : Ω[R⁄k] →ₗ[R] K ⊗[R] Ω[R⁄k] := TensorProduct.mk R K Ω[R⁄k] 1
  let hbc := TensorProduct.isBaseChange R Ω[R⁄k] K
  let e : ((K ⊗[R] Ω[R⁄k]) →ₗ[K] K) ≃ₗ[K] (Ω[R⁄k] →ₗ[R] K) :=
    { toFun := fun f => (f.restrictScalars R).comp t
      invFun := hbc.lift
      left_inv := fun f => hbc.algHom_ext _ _ (fun ω => hbc.lift_eq _ ω)
      right_inv := hbc.lift_comp
      map_add' := fun _ _ => by ext ω; rfl
      map_smul' := fun _ _ => by ext ω; rfl }
  let v : (Ω[R⁄k] →ₗ[R] K) ≃ₗ[K] Derivation k R K :=
    { (KaehlerDifferential.linearMapEquivDerivation (M := K) k R).toEquiv with
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  exact e.trans v

variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [CommRing K] [Algebra κ K] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Odd reduced-H derivations, with the same unnormalized fixed ring. -/
def residualOddReducedDerivationEquiv (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
    letI := L.residualOddFixedIdentityAlgebra D (K := K) i ho
    Derivation κ (L.residualReducedQuadraticRing D i) K ≃ₗ[K]
      Derivation κ (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) K := by
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  exact counitDerivationEquiv (L.residualOddFixedReducedAlgEquiv D i ho)
    (QuadraticOrthogonal.fixedIdentityCoordinateMap (T := K)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (L.residualOddRadicalVector D i ho))
    ((Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)))
    (L.residualOddFixedReducedAlgEquiv_counit D i ho)

/-- Even reduced-H derivations, with the same entire full ring. -/
def residualEvenReducedDerivationEquiv (i : ℕ) (he : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
    letI := L.residualQuadraticIdentityAlgebra D (K := K) i
    Derivation κ (L.residualReducedQuadraticRing D i) K ≃ₗ[K]
      Derivation κ (L.residualQuadraticRing D i) K := by
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  exact (counitDerivationEquiv (L.residualEvenReducedFullAlgEquiv D i he)
    ((Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)))
    (QuadraticOrthogonal.identityCoordinateMap (B := K)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i))
    (L.residualEvenReducedFullAlgEquiv_counit D i he)).symm

/-- The reduced identity cotangent dual and derivations use the same K-action. -/
def residualReducedQuadraticCotangentDerivationEquiv (i : ℕ) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
    ((K ⊗[L.residualReducedQuadraticRing D i] Ω[L.residualReducedQuadraticRing D i⁄κ]) →ₗ[K] K)
      ≃ₗ[K] Derivation κ (L.residualReducedQuadraticRing D i) K := by
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  exact counitCotangentDerivationEquiv ((Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)))

variable (E : Type u) [Field E] [Algebra κ E]

/-- The reduced factor has finite receiving tangent space and the binomial dimension, including rank0/1. No caller finiteness/rank certificate. -/
theorem residualReducedQuadraticDerivation_dimension (i : ℕ) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    let eH := (Algebra.ofId κ E).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.residualReducedQuadraticRing D i) E := eH.toAlgebra
    Module.Finite E (Derivation κ (L.residualReducedQuadraticRing D i) E) ∧
      Module.finrank E (Derivation κ (L.residualReducedQuadraticRing D i) E) =
        L.residualDimension D i * (L.residualDimension D i - 1) / 2 := by
  classical
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let eH := (Algebra.ofId κ E).comp
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
  letI : Algebra (L.residualReducedQuadraticRing D i) E := eH.toAlgebra
  letI : IsScalarTower κ (L.residualReducedQuadraticRing D i) E :=
    IsScalarTower.of_algebraMap_eq (fun a => (eH.commutes a).symm)
  constructor
  · letI : Algebra.FiniteType κ (L.residualQuadraticRing D i) :=
      QuadraticOrthogonal.finiteType (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    letI : Algebra.FiniteType κ (L.residualReducedQuadraticRing D i) := inferInstance
    letI : Module.Finite (L.residualReducedQuadraticRing D i)
        Ω[L.residualReducedQuadraticRing D i⁄κ] := inferInstance
    letI : Module.Finite E
        (E ⊗[L.residualReducedQuadraticRing D i] Ω[L.residualReducedQuadraticRing D i⁄κ]) :=
      inferInstance
    exact Module.Finite.equiv (L.residualReducedQuadraticCotangentDerivationEquiv D (K := E) i)
  · rcases Nat.even_or_odd (L.residualDimension D i) with he | ho
    · letI := L.residualQuadraticIdentityAlgebra D (K := E) i
      letI := L.residualQuadraticIdentityTower D (K := E) i
      have hd : Module.finrank E (Derivation κ (L.residualQuadraticRing D i) E) =
          L.residualDimension D i * (L.residualDimension D i - 1) / 2 :=
        (counitCotangentDerivationEquiv (QuadraticOrthogonal.identityCoordinateMap (B := E)
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i))).symm.finrank_eq.trans
            (QuadraticOrthogonal.identityCotangentDual_finrank (L.residualQuadraticBasis D i)
              (L.residualQuadratic D i) (L.residualEvenPolar_nondegenerate D (K := E) i he))
      exact (L.residualEvenReducedDerivationEquiv D (K := E) i he).finrank_eq.trans hd
    · letI := L.residualOddFixedIdentityAlgebra D (K := E) i ho
      letI := L.residualOddFixedIdentityTower D (K := E) i ho
      obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
      let eD :
          ((E ⊗[QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
            (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)]
              Ω[QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
                (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)⁄κ]) →ₗ[E] E)
            ≃ₗ[E] Derivation κ
              (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
                (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) E :=
        counitCotangentDerivationEquiv (k := κ) (K := E)
          (R := QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
            (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho))
          (QuadraticOrthogonal.fixedIdentityCoordinateMap (T := E)
            (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
            (L.residualOddRadicalVector D i ho))
      have hd : Module.finrank E
          (Derivation κ (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
            (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) E) =
              L.residualDimension D i * (L.residualDimension D i - 1) / 2 :=
        eD.symm.finrank_eq.trans
            (QuadraticOrthogonal.fixedIdentityCotangentDual_finrank (L.residualQuadraticBasis D i)
              (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) hQr hker)
      exact (L.residualOddReducedDerivationEquiv D (K := E) i ho).finrank_eq.trans hd

end LocalDensityMass.BasedLattice
