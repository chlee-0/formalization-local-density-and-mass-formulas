import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualPairRealization
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualPhiDerivativeCoordinates
import LocalDensityMass.Geometry.Residual.ResidualQuadraticFullPointCoordinates

/-! Source derivations realize the normalized polar matrices. -/
noncomputable section
open Module IsLocalRing CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D) (K : Type u) [CommRing K] [Algebra κ K]
  [IsAdicComplete (maximalIdeal A) A]

include hi in
/-- A source tangent is chosen internally for each residual pair. Both
component arrays are the normalized source T_vw. All other components vanish. -/
theorem reflectionResidualPair_derivative_realization
    (v w : letI := L.residualModule D i; K ⊗[κ] L.Residual D i)
    (hv : letI := L.residualModule D i
      IsUnit (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v))
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    let eG := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
    let N := LinearMap.toMatrix ((L.residualQuadraticBasis D i).baseChange K)
      ((L.residualQuadraticBasis D i).baseChange K)
      ((↑(hv.unit⁻¹) : K) •
        (((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip v).smulRight w +
         ((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip w).smulRight v))
    ∃ d : Derivation κ (L.componentResidueRing D m) K,
      (∀ (s : Bool) (a b : Fin (L.residualDimension D i)),
        L.residualProductComponentDerivationMap D m hm i K d
          (L.residualReducedQuadraticQuotient D i
            (Ideal.Quotient.mk _ (MvPolynomial.X (s,a,b)))) = N a b) ∧
      ∀ j : ℕ, i ≠ j →
        letI := L.residualModule D j
        letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D j)) :=
          L.residualReducedQuadraticGroup D j
        let eH := (Algebra.ofId κ K).comp
          (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D j))
        letI : Algebra (L.residualReducedQuadraticRing D j) K := eH.toAlgebra
        L.residualProductComponentDerivationMap D m hm j K d = 0 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  let eG := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualProductGroup D
  letI := L.residualReducedQuadraticGroup D i
  dsimp only
  have hcoeff (M : Matrix (Fin (L.residualDimension D i)) (Fin (L.residualDimension D i)) K)
      (a b : Fin (L.residualDimension D i)) :
      (((1 : Matrix (Fin (L.residualDimension D i)) (Fin (L.residualDimension D i)) (DualNumber K)) +
        M.map (fun t => (inr t : DualNumber K))) a b).snd = M a b := by
    change (((if a = b then (1 : DualNumber K) else 0) + inr (M a b)).snd) = M a b
    split_ifs <;> change (0 : K) + M a b = M a b <;> exact zero_add _
  obtain ⟨x,y,hx,hxv,hyw,hid,hM,hInv,hOther⟩ :=
    L.reflectionResidualPair_firstOrder_realization D i K hi v w hv m hm
  refine ⟨L.reflectionDualSourceDerivation D i hi K x y hx m, ?_, ?_⟩
  · intro s a b
    have hc := L.residualReducedQuadraticFullPointHom_coordinate D i (DualNumber K)
      ((L.reflectionDualLeftCenteredPoint D i hi K x y hx m ≫
        L.residualProductMap D m hm) ≫ L.residualProductProjection D i) s a b
    refine (L.reflectionDualComponentDerivation_phi_coordinate D i hi K x y hx m hm i
      (L.residualReducedQuadraticQuotient D i
        (Ideal.Quotient.mk _ (MvPolynomial.X (s,a,b))))).trans ?_
    refine (congrArg (fun z : DualNumber K => z.snd) hc).trans ?_
    cases s
    · change ((L.residualReducedQuadraticFullPointHom D i (DualNumber K)
        ((L.reflectionDualLeftCenteredPoint D i hi K x y hx m ≫
          L.residualProductMap D m hm) ≫ L.residualProductProjection D i)).val.matrix a b).snd = _
      exact (congrArg (fun M : Matrix (Fin (L.residualDimension D i))
        (Fin (L.residualDimension D i)) (DualNumber K) => (M a b).snd) hM).trans
          (hcoeff _ a b)
    · change ((L.residualReducedQuadraticFullPointHom D i (DualNumber K)
        ((L.reflectionDualLeftCenteredPoint D i hi K x y hx m ≫
          L.residualProductMap D m hm) ≫ L.residualProductProjection D i)).val.inverse a b).snd = _
      exact (congrArg (fun M : Matrix (Fin (L.residualDimension D i))
        (Fin (L.residualDimension D i)) (DualNumber K) => (M a b).snd) hInv).trans
          (hcoeff _ a b)
  · intro j hij
    letI := L.residualModule D j
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D j)) :=
      L.residualReducedQuadraticGroup D j
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D j))
    letI : Algebra (L.residualReducedQuadraticRing D j) K := eH.toAlgebra
    apply Derivation.ext
    intro r
    have he := congrArg
      (fun p : AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶
          AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D j) =>
        (AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D j) p r).snd)
      (hOther j hij)
    have hu := AffineEtaleReduction.coordinates_one (A := κ)
      (L.residualReducedQuadraticRing D j) (T := DualNumber K)
    exact (L.reflectionDualComponentDerivation_phi_coordinate D i hi K x y hx m hm j r).trans
      (he.trans ((congrArg (fun f : L.residualReducedQuadraticRing D j →ₐ[κ] DualNumber K =>
        (f r).snd) hu).trans (by rfl)))

end LocalDensityMass.BasedLattice
