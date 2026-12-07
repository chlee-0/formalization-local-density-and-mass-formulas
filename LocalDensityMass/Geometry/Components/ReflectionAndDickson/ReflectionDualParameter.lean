import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReceivingCenter
import Mathlib.Algebra.DualNumber

/-! Concrete dual-number parameters in the same reflection open.
No caller dual lift, receiving reducedness or tangent formula is assumed. -/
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
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "q" => MvPolynomial.map D.reduction
  (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)
local notation "xε" => fun j => (inl (x j) : DualNumber K) + inr (w j)

/-- The parameter is the localized evaluation on its canonical Bred model. -/
def reflectionCoordinateParameter (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    Bred →ₐ[κ] K := by
  let ev : Localization.Away q →ₐ[κ] K := PrincipalOpen.lift (A := κ) (T := K) q ⟨x, hx⟩
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  let e : Bred ≃ₐ[κ] Localization.Away q := L.reflectionRawParameterLocalizationEquiv D i hi
  exact ev.comp e.toAlgHom

/-- Every tensor-polynomial coefficient has its entire value. -/
theorem reflectionCoordinateParameter_polynomial (hx : IsUnit (MvPolynomial.aeval x q)) (a : κ)
    (f : MvPolynomial (Fin n) A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.reflectionCoordinateParameter D i hi K x hx
      (Ideal.Quotient.mk (nilradical B) (a ⊗ₜ[A] (algebraMap _ R f))) =
        algebraMap κ K a * MvPolynomial.aeval x (MvPolynomial.map D.reduction f) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change PrincipalOpen.lift q ⟨x, hx⟩
    (L.reflectionRawParameterLocalizationEquiv D i hi
      (Ideal.Quotient.mk (nilradical B) (a ⊗ₜ[A] (algebraMap _ R f)))) = _
  rw [L.reflectionRawParameterLocalizationEquiv_mk_tmul, map_mul,
    AlgHom.commutes, PrincipalOpen.lift_algebraMap]

/-- The v+epsilon*w polynomial value is a unit, derived from its base value. -/
theorem reflectionDualPolynomial_unit (hx : IsUnit (MvPolynomial.aeval x q)) :
    IsUnit (MvPolynomial.aeval xε q) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  have h : (MvPolynomial.aeval xε q).fst = MvPolynomial.aeval x q := by
    have hf : (fun j => (fstHom κ K K) ((inl (x j) : DualNumber K) + inr (w j))) = x := by
      funext j
      change x j + 0 = x j
      exact add_zero _
    change (fstHom κ K K) (MvPolynomial.aeval xε q) = MvPolynomial.aeval x q
    rw [MvPolynomial.comp_aeval_apply, hf]
  rw [h]
  exact hx

/-- The concrete dual parameter retains the canonical localization and coordinates. -/
def reflectionDualParameter (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    Bred →ₐ[κ] DualNumber K := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.reflectionCoordinateParameter D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)

/-- All polynomial coefficients are evaluated at the dual coordinates. -/
theorem reflectionDualParameter_polynomial (hx : IsUnit (MvPolynomial.aeval x q)) (a : κ)
    (f : MvPolynomial (Fin n) A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.reflectionDualParameter D i hi K x w hx
      (Ideal.Quotient.mk (nilradical B) (a ⊗ₜ[A] (algebraMap _ R f))) =
        algebraMap κ (DualNumber K) a * MvPolynomial.aeval xε (MvPolynomial.map D.reduction f) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.reflectionCoordinateParameter_polynomial D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx) a f

/-- The entire dual parameter specializes to its base-parameter, including the inverse. -/
theorem reflectionDualParameter_specialization (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (fstHom κ K K).comp (L.reflectionDualParameter D i hi K x w hx) =
      L.reflectionCoordinateParameter D i hi K x hx := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let hdual := L.reflectionDualPolynomial_unit D i K x w hx
  have h : (fstHom κ K K).comp (PrincipalOpen.lift q ⟨xε, hdual⟩) =
      PrincipalOpen.lift q ⟨x, hx⟩ := by
    apply IsLocalization.algHom_ext (Submonoid.powers q)
    apply MvPolynomial.algHom_ext
    intro j
    change (fstHom κ K K)
      (PrincipalOpen.lift q ⟨xε, hdual⟩ (algebraMap _ _ (MvPolynomial.X j))) =
        PrincipalOpen.lift q ⟨x, hx⟩ (algebraMap _ _ (MvPolynomial.X j))
    rw [PrincipalOpen.lift_algebraMap, PrincipalOpen.lift_algebraMap,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    change x j + 0 = x j
    exact add_zero _
  apply AlgHom.ext
  intro z
  change (fstHom κ K K) (PrincipalOpen.lift q ⟨xε, hdual⟩
    (L.reflectionRawParameterLocalizationEquiv D i hi z)) =
      PrincipalOpen.lift q ⟨x, hx⟩ (L.reflectionRawParameterLocalizationEquiv D i hi z)
  exact AlgHom.congr_fun h (L.reflectionRawParameterLocalizationEquiv D i hi z)

variable [IsAdicComplete (maximalIdeal A) A]

/-- The manuscript's left-centered dual point in the same group. -/
def reflectionDualLeftCenteredPoint (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueGroupObject D m
    AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueGroupObject D m
  exact L.reflectionLeftCenteredPoint D i m (DualNumber K)
    ((inlAlgHom κ K K).comp (L.reflectionCoordinateParameter D i hi K x hx))
    (L.reflectionDualParameter D i hi K x w hx)

/-- The concrete v+epsilon*w reflection, left-centered at v, actually reduces to I. -/
theorem reflectionDualLeftCenteredPoint_identity (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueGroupObject D m
    AffineEtaleReduction.affineMap (fstHom κ K K) ≫
      L.reflectionDualLeftCenteredPoint D i hi K x w hx m =
        (1 : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueGroupObject D m
  have h : (fstHom κ K K).comp
      ((inlAlgHom κ K K).comp (L.reflectionCoordinateParameter D i hi K x hx)) =
        (fstHom κ K K).comp (L.reflectionDualParameter D i hi K x w hx) := by
    rw [L.reflectionDualParameter_specialization D i hi K x w hx]
    apply AlgHom.ext
    intro z
    rfl
  exact L.reflectionLeftCenteredPoint_specialization D i m (DualNumber K)
    ((inlAlgHom κ K K).comp (L.reflectionCoordinateParameter D i hi K x hx))
    (L.reflectionDualParameter D i hi K x w hx) K (fstHom κ K K) h

end LocalDensityMass.BasedLattice
