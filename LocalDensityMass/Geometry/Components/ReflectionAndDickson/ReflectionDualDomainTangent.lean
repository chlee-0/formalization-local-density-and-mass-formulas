import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualDomainDerivation

noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D) (K : Type u) [CommRing K] [Algebra κ K]
  (x w : Fin n → K)
local notation "q" => MvPolynomial.map D.reduction
  (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)
variable [IsAdicComplete (maximalIdeal A) A]

/-- The source tangent, valued in K with its fixed identity action. -/
def reflectionDualSourceDerivation
    (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    let e := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    letI : Algebra (L.componentResidueRing D m) K := e.toAlgebra
    Derivation κ (L.componentResidueRing D m) K := by
  letI := L.componentResidueRingAlgebra D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
  let e := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  letI : Algebra (L.componentResidueRing D m) K := e.toAlgebra
  let eDual := (inlAlgHom κ K K).comp e
  letI : Algebra (L.componentResidueRing D m) (DualNumber K) := eDual.toAlgebra
  letI : SMul (L.componentResidueRing D m) (DualNumber K) := Algebra.toSMul
  letI : Module (L.componentResidueRing D m) (DualNumber K) := Algebra.toModule
  letI : IsScalarTower κ (L.componentResidueRing D m) K :=
    IsScalarTower.of_algebraMap_eq (fun a => (e.commutes a).symm)
  letI : IsScalarTower κ (L.componentResidueRing D m) (DualNumber K) :=
    IsScalarTower.of_algebraMap_eq (fun a => (eDual.commutes a).symm)
  let l : DualNumberTangent.ideal K →ₗ[L.componentResidueRing D m] K :=
    { toFun := fun z => z.val.snd
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r z
        change (inl (e r) * z.val).snd = e r * z.val.snd
        simp [DualNumber.snd_mul] }
  exact l.compDer (L.reflectionDualSourceIdealDerivation D i hi K x w hx m)

theorem reflectionDualSourceDerivation_apply
    (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ)
    (r : L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    let e := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    letI : Algebra (L.componentResidueRing D m) K := e.toAlgebra
    L.reflectionDualSourceDerivation D i hi K x w hx m r =
      (L.reflectionDualSourceCoordinates D i hi K x w hx m r).snd := by
  exact L.reflectionDualSourceIdealDerivation_snd D i hi K x w hx m r

end LocalDensityMass.BasedLattice
