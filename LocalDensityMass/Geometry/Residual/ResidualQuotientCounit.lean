import LocalDensityMass.Geometry.Residual.ResidualQuadraticIdentityCounit
import LocalDensityMass.Foundations.GroupSchemes.OddFixedReducedBridge
import LocalDensityMass.Foundations.GroupSchemes.EvenReducedFullBridge

/-! Same odd/even quotient equivalences preserve identity actions. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)


variable {K : Type u} [CommRing K] [Algebra κ K]

/-- The odd equivalence preserves the reduced identity on the entire fixed ring. -/
theorem residualOddFixedReducedAlgEquiv_counit (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    ((Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))).comp
      (L.residualOddFixedReducedAlgEquiv D i ho).toAlgHom =
        QuadraticOrthogonal.fixedIdentityCoordinateMap (T := K)
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
          (L.residualOddRadicalVector D i ho) := by
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let eH := AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)
  let qR := L.residualReducedQuadraticQuotient D i
  let qF := QuadraticOrthogonal.fixedQuotient (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)
  let e := L.residualOddFixedReducedAlgEquiv D i ho
  let idκ := QuadraticOrthogonal.identityCoordinateMap (B := κ)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
  let idK := QuadraticOrthogonal.identityCoordinateMap (B := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
  let fK := QuadraticOrthogonal.fixedIdentityCoordinateMap (T := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    (L.residualOddRadicalVector D i ho)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change algebraMap κ K (eH (e (qF y))) = fK (qF y)
  have he : e (qF y) = qR y := L.residualOddFixedReducedAlgEquiv_quotient D i ho y
  have hκ : eH (qR y) = idκ y :=
    AlgHom.congr_fun (L.residualReducedQuadratic_actualCounit_quotient D i) y
  have hn : (Algebra.ofId κ K).comp idκ = idK :=
    QuadraticOrthogonal.identityCoordinateMap_natural (A := κ) (M := L.Residual D i)
      (B := κ) (C := K) (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (Algebra.ofId κ K)
  have hK : algebraMap κ K (idκ y) = idK y :=
    congrArg (fun f : QuadraticOrthogonal.Ring (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) →ₐ[κ] K => f y) hn
  have hF : fK (qF y) = idK y :=
    AlgHom.congr_fun (QuadraticOrthogonal.fixedIdentityCoordinateMap_comp
      (T := K) (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (L.residualOddRadicalVector D i ho)) y
  have hq : algebraMap κ K (eH (e (qF y))) = algebraMap κ K (eH (qR y)) :=
    congrArg (fun z : L.residualReducedQuadraticRing D i => algebraMap κ K (eH z)) he
  have hc : algebraMap κ K (eH (qR y)) = idK y :=
    (congrArg (algebraMap κ K) hκ).trans hK
  exact hq.trans (hc.trans hF.symm)

/-- The even equivalence preserves the reduced identity on every coordinate. -/
theorem residualEvenReducedFullAlgEquiv_counit (i : ℕ)
    (he : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    (QuadraticOrthogonal.identityCoordinateMap (B := K)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i)).comp
      (L.residualEvenReducedFullAlgEquiv D i he).toAlgHom =
        (Algebra.ofId κ K).comp
          (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)) := by
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let eH := AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)
  let qR := L.residualReducedQuadraticQuotient D i
  let e := L.residualEvenReducedFullAlgEquiv D i he
  let idκ := QuadraticOrthogonal.identityCoordinateMap (B := κ)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
  let idK := QuadraticOrthogonal.identityCoordinateMap (B := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change idK (e (qR y)) = algebraMap κ K (eH (qR y))
  have hq : e (qR y) = y := L.residualEvenReducedFullAlgEquiv_quotient D i he y
  have hκ : eH (qR y) = idκ y :=
    AlgHom.congr_fun (L.residualReducedQuadratic_actualCounit_quotient D i) y
  have hn : (Algebra.ofId κ K).comp idκ = idK :=
    QuadraticOrthogonal.identityCoordinateMap_natural (A := κ) (M := L.Residual D i)
      (B := κ) (C := K) (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (Algebra.ofId κ K)
  have hK : algebraMap κ K (idκ y) = idK y :=
    congrArg (fun f : QuadraticOrthogonal.Ring (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) →ₐ[κ] K => f y) hn
  have hc : algebraMap κ K (eH (qR y)) = idK y :=
    (congrArg (algebraMap κ K) hκ).trans hK
  exact (congrArg idK hq).trans hc.symm

end LocalDensityMass.BasedLattice
