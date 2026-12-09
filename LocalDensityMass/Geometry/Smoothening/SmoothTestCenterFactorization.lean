import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import LocalDensityMass.Geometry.Smoothening.SmoothTestFiberNilpotence

/-! Scheme-theoretic full-centre containment for smooth affine tests.
The same special fibre is reduced by constructed rational local domains
and faithful field extension. Nilpotence is therefore zero; saturated divisions
and unique step lifts use the previous maps, without a certificate. -/
noncomputable section
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.SmoothTestCenterFactorization
open IsLocalRing AffineEtaleReduction
universe u
variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]

/-- Scalar Smooth derives reducedness of the test fibre. -/
theorem specialFiber_reduced [IsLocalRing A] [Algebra.Smooth A S] :
    IsReduced (ResidueField A ⊗[A] S) :=
  SmoothFieldReduced.reduced (K := ResidueField A) (R := ResidueField A ⊗[A] S)

variable [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Algebra.Smooth A S]
variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
  [GrpObj (affine (A := A) R)]
variable (k : Type u) [Field k] [Algebra A k]
  (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
local instance closureScalars : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance closureAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance residueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

include hk in
/-- Every full-centre equation is zero in the same smooth-test special fibre. -/
theorem integralEquation_specialFiber_zero (π : A) (hπ : Irreducible π)
    (φ : R →ₐ[A] S) {r : R}
    (hr : r ∈ Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)) :
    (1 ⊗ₜ[A] φ r : ResidueField A ⊗[A] S) = 0 := by
  letI := specialFiber_reduced (A := A) (S := S)
  exact (SmoothTestFiberNilpotence.integralEquation_specialFiber_nilpotent
    R k hk π hπ φ hr).eq_zero

include hk in
/-- Entire scheme-theoretic centre containment, rather than radical containment. -/
theorem integralIdeal_map_le_uniformizer (π : A) (hπ : Irreducible π)
    (φ : R →ₐ[A] S) :
    (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)).map φ.toRingHom ≤
      Ideal.span ({algebraMap A S π} : Set S) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  letI : Algebra S (ResidueField A ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
  rw [← ScalarReductionKernel.kernel_eq_span A (ResidueField A) S residue_surjective π
    (ker_residue.trans hπ.maximalIdeal_eq)]
  exact integralEquation_specialFiber_zero R k hk π hπ φ hr

include hk in
/-- ALL retained full-centre generators admit literal uniformizer divisions. -/
theorem centerCondition (π : A) (hπ : Irreducible π) (φ : R →ₐ[A] S) :
    AffineDilatation.CenterCondition A R π
      (Dilatation.generators (A := A) R k (AlgebraicClosure k)) φ := by
  letI := specialFiber_reduced (A := A) (S := S)
  exact SmoothTestFiberNilpotence.centerCondition_of_reducedFiber R k hk π hπ φ

include hk in
/-- Unique affine smooth-test factorization through the saturated step.
Reducedness is derived, with no extra test-fibre premise. -/
theorem existsUnique_dilatation_lift
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (π : A) (hπ : Irreducible π) (φ : R →ₐ[A] S) :
    ∃! g : Dilatation.Ring (A := A) R F k (AlgebraicClosure k) π →ₐ[A] S,
      g.comp (AffineDilatation.comparison A F R π
        (Dilatation.generators (A := A) R k (AlgebraicClosure k))) = φ := by
  letI := specialFiber_reduced (A := A) (S := S)
  exact SmoothTestFiberNilpotence.existsUnique_dilatation_lift_of_reducedFiber
    R k hk F π hπ φ

end LocalDensityMass.SmoothTestCenterFactorization
