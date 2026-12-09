import LocalDensityMass.Lattice.GeometricHyperbolicSplitting
import LocalDensityMass.Geometry.Residual.ResidualSeparableSquare

/-! Supported hyperbolic actors in the residual identity group.
These give reciprocal eigenpairs and fix their entire polar complement; they
do not yet supply a separable characteristic polynomial on the whole space. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance hyperbolicFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
local instance hyperbolicProductGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance hyperbolicIdentityGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance hyperbolicInclusionHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D

/-- Every even-symmetry word has a H0 lift supported at the factor, with the entire product-group triangle. -/
theorem exists_residualSupportedEvenIdentityLift (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ g : Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)),
      g ∈ Quadratic.quadraticEvenSymmetrySubgroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) →
      ∃ p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D,
        p ≫ L.residualIdentityInclusion D =
          (L.residualReducedOrthogonalMulEquiv D i K).symm g ≫ L.residualSupportedFactor D i := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualSupportedFactor_isMonHom D i
  let X := AffineEtaleReduction.affine (A := κ) K
  let e := L.residualReducedOrthogonalMulEquiv D i K
  let ψ := (GroupSchemeKernel.pointHom (L.residualSupportedFactor D i) X).comp e.symm.toMonoidHom
  let φ := GroupSchemeKernel.pointHom (L.residualIdentityInclusion D) X
  have hle : Quadratic.quadraticEvenSymmetrySubgroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) ≤
      φ.range.comap ψ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v,hv,w,hw,rfl⟩
    obtain ⟨p,hp,_⟩ := L.exists_residualSymmetryPairIdentityLift D i K v hv w hw
    refine ⟨p,?_⟩
    change p ≫ L.residualIdentityInclusion D = e.symm _ ≫ L.residualSupportedFactor D i
    rw [hp]
    congr 1
    apply e.injective
    rw [map_mul,map_inv,L.residualSymmetryPoint_orthogonal D i K,
      L.residualSymmetryPoint_orthogonal D i K,Quadratic.quadraticSymmetry_inv,e.apply_symm_apply]
  intro g hg
  exact hle hg

/-- The supported lift retains the whole operator and makes
every other residual operator the identity, including omitted factors. -/
theorem residualSupportedEvenIdentityLift_operators (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI := L.residualModule D i
    ∀ (g : Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)))
      (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D),
      p ≫ L.residualIdentityInclusion D =
        (L.residualReducedOrthogonalMulEquiv D i K).symm g ≫ L.residualSupportedFactor D i →
      L.residualIdentityFieldOperator D i K p = g.val.toLinearMap ∧
        ∀ j, j ≠ i → L.residualIdentityFieldOperator D j K p = 1 := by
  letI := L.residualModule D i
  intro g p hp
  have hproj (j : ℕ) : p ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D j =
      (L.residualReducedOrthogonalMulEquiv D i K).symm g ≫
        L.residualSupportedFactor D i ≫ L.residualProductProjection D j := by
    rw [← Category.assoc,hp,Category.assoc]
  constructor
  · change L.residualReducedFieldOperator D i K (p ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D i) = _
    rw [hproj i,L.residualSupportedFactor_projection D i i,L.residualSupportedFactorLeg_own D i,Category.comp_id]
    change ((L.residualReducedOrthogonalMulEquiv D i K) ((L.residualReducedOrthogonalMulEquiv D i K).symm g)).val.toLinearMap = _
    rw [MulEquiv.apply_symm_apply]
  · intro j hj
    change L.residualReducedFieldOperator D j K (p ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D j) = _
    rw [hproj j,L.residualSupportedFactor_projection D i j]
    have hleg : L.residualSupportedFactorLeg D i j = 1 := by simp [residualSupportedFactorLeg,Ne.symm hj]
    rw [hleg,MonObj.comp_one,map_one]

/-- Same even residual space constructs its hyperbolic pair and
a supported H0 point with reciprocal eigenvalues. The entire common
polar perpendicular is fixed. No split basis/component certificate is input. -/
theorem exists_residualEvenHyperbolicActor (i : ℕ) (heven : Even (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    letI := L.residualModule D i
    ∀ (x : K ⊗[κ] L.Residual D i), x ≠ 0 → ∀ t : K, t ≠ 0 →
      ∃ (e f : K ⊗[κ] L.Residual D i)
        (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D),
        ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) e = 0 ∧
        ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) f = 0 ∧
        QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) e f = 1 ∧
        L.residualIdentityFieldOperator D i K p e = t•e ∧
        L.residualIdentityFieldOperator D i K p f = t⁻¹•f ∧
        (∀ c, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) c e = 0 →
          QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) c f = 0 →
          L.residualIdentityFieldOperator D i K p c = c) ∧
        ∀ j, j ≠ i → L.residualIdentityFieldOperator D j K p = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro x hx t ht
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  have hN := L.residualEvenPolar_nondegenerate D (K := K) i heven
  obtain ⟨e,f,he,hf,hef⟩ := Quadratic.exists_hyperbolic_pair Q hN x hx
  obtain ⟨g,hg,hge,hgf,hgc⟩ := Quadratic.exists_hyperbolic_diagonal Q e f he hf hef t ht
  obtain ⟨p,hp⟩ := L.exists_residualSupportedEvenIdentityLift D i K g hg
  obtain ⟨hop,hother⟩ := L.residualSupportedEvenIdentityLift_operators D i K g p hp
  refine ⟨e,f,p,he,hf,hef,?_,?_,?_,hother⟩
  · rw [hop]; exact hge
  · rw [hop]; exact hgf
  · rw [hop]; exact hgc

end LocalDensityMass.BasedLattice
