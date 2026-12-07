import LocalDensityMass.Foundations.OrthogonalGroups.OddTransvectionRange
import LocalDensityMass.Geometry.Residual.OddResidualPolarGroup

/-! Odd residual full groups contain every quotient transvection word
and provide vector/pair corrections. Generation is not assumed. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K] [IsAlgClosed K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same full matrix group lifts every quotient transvection word,
without a completeness, terminal-bound or generation premise. -/
theorem residualOddPointPolarHom_transvection_range (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      Quadratic.transvectionSubgroup
        (Quadratic.quotientPolar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr)
        (Quadratic.quotientPolar_isAlt _ r hr) ≤
        (L.residualOddPointPolarHom D i ho r hQr hr).range := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro r hQr hr z hz
  obtain ⟨g,hg⟩ := Quadratic.transvectionSubgroup_le_radicalQuotient_range
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr hQr
    (L.residualPolarKernel_eq_line D i ho r hQr hr) hz
  let e := QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) K
  refine ⟨e.symm g,?_⟩
  change Quadratic.radicalQuotientHom _ r hr hQr _ (e (e.symm g)) = z
  rw [e.apply_symm_apply]
  exact hg

/-- Full matrix points move any nonzero quotient vector to any
other. The witness comes from the generated subgroup, not a group hypothesis. -/
theorem residualOddPointPolarHom_transitive (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (x y : (K ⊗[κ] L.Residual D i) ⧸ Quadratic.radicalLine (K := K) r),
      x ≠ 0 → y ≠ 0 →
      ∃ g : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K,
        (L.residualOddPointPolarHom D i ho r hQr hr g).val x = y := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro r hQr hr x y hx hy
  have hn := Quadratic.quotientPolar_nondegenerate
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr
    (L.residualPolarKernel_eq_line D i ho r hQr hr)
  obtain ⟨a,ha,haxy⟩ := Quadratic.transvectionSubgroup_transitive _
    (Quadratic.quotientPolar_isAlt _ r hr) hn x y hx hy
  obtain ⟨g,hg⟩ := L.residualOddPointPolarHom_transvection_range D i ho r hQr hr ha
  exact ⟨g,hg.symm ▸ haxy⟩

/-- Matrix correction fixes both members of a symplectic pair,
retaining the product and all forward/inverse coordinates. -/
theorem residualOddPointPolarHom_correct_pair (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (e f : (K ⊗[κ] L.Residual D i) ⧸ Quadratic.radicalLine (K := K) r)
      (_hef : Quadratic.quotientPolar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr e f = 1)
      (g : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K),
      ∃ a : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K,
        (L.residualOddPointPolarHom D i ho r hQr hr (a*g)).val e = e ∧
        (L.residualOddPointPolarHom D i ho r hQr hr (a*g)).val f = f := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro r hQr hr e f hef g
  have hn := Quadratic.quotientPolar_nondegenerate
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr
    (L.residualPolarKernel_eq_line D i ho r hQr hr)
  obtain ⟨b,hb,hbe,hbf⟩ := Quadratic.transvectionSubgroup_correct_pair _
    (Quadratic.quotientPolar_isAlt _ r hr) hn e f hef (L.residualOddPointPolarHom D i ho r hQr hr g)
  obtain ⟨a,ha⟩ := L.residualOddPointPolarHom_transvection_range D i ho r hQr hr hb
  let φ := L.residualOddPointPolarHom D i ho r hQr hr
  have hmul : φ (a*g) = b * φ g :=
    (φ.map_mul a g).trans (congrArg (fun t => t * φ g) ha)
  exact ⟨a,hmul.symm ▸ hbe,hmul.symm ▸ hbf⟩

end LocalDensityMass.BasedLattice
