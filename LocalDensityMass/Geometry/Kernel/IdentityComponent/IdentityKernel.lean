import LocalDensityMass.Foundations.GroupSchemes.WholeRhoModelIso
import LocalDensityMass.Geometry.Smoothening.IntegralTangentDerivation
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointEvaluation

/-! Identity cotangent coordinates in the same integral psi kernel. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open IsLocalRing AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A

/-- Every stable-end coordinate survives in the whole quotient. -/
def wholeRhoEndCoordinate
    (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) : L.wholeRhoFibreRing D :=
  (Ideal.Quotient.mkₐ A (L.wholeRhoIdeal D))
    (algebraMap (MvPolynomial (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A)
      (L.unitOpenRing D) (MvPolynomial.X j))

/-- Whole point coordinates are the same stable tensor coefficients. -/
theorem wholeRhoEndCoordinate_point (R : Type u) [CommRing R] [Algebra A R]
    (h : L.wholeRhoFibreRing D →ₐ[A] R)
    (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    (L.stableTensorBasis D R).repr
      (L.wholeRhoFibrePointEquiv D R h).val.val.val.snd j=
        h (L.wholeRhoEndCoordinate D j) := by
  rw [L.wholeRhoFibrePointEquiv_val D R,L.unitOpenPointEquiv_val D R]
  change ((L.stableTensorBasis D R).equivFun
    ((L.stableTensorBasis D R).equivFun.symm
      (PrincipalOpen.coordinates (L.unitDeterminantPolynomial D)
        (h.comp (Ideal.Quotient.mkₐ A (L.wholeRhoIdeal D)))))) j=_
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The identity is the formal unit one in the entire rho zero fibre. -/
def wholeRhoIdentityPoint : L.wholeRhoFibreRing D →ₐ[A] A :=
  (L.wholeRhoFibrePointEquiv D A).symm ⟨1,by
    change L.stableTensorPhi D A 0+L.stableTensorPsi D A 0=0
    rw [map_zero,map_zero,zero_add]⟩

/-- Its whole two-sided formal unit is exactly one. -/
theorem wholeRhoIdentityPoint_unit :
    (L.wholeRhoFibrePointEquiv D A (L.wholeRhoIdentityPoint D)).val=1 :=
  congrArg Subtype.val ((L.wholeRhoFibrePointEquiv D A).apply_symm_apply _)

/-- Both naive identity arrays are retained. -/
theorem wholeRhoIdentityPoint_naive :
    L.wholeRhoNaivePoint D A (L.wholeRhoIdentityPoint D)=1 := by
  apply NaiveOrthogonal.Point.ext
  · rw [L.wholeRhoNaivePoint_matrix D A,L.wholeRhoIdentityPoint_unit D]
    exact (L.unitMonoidMatrix D A).toOneHom.map_one'
  · rw [L.wholeRhoNaivePoint_inverse D A,L.wholeRhoIdentityPoint_unit D]
    change (L.unitMonoidMatrix D A) 1=1
    exact (L.unitMonoidMatrix D A).toOneHom.map_one'

/-- Every stable-end identity coordinate is zero, without a radical. -/
theorem wholeRhoIdentityPoint_coordinate
    (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    L.wholeRhoIdentityPoint D (L.wholeRhoEndCoordinate D j)=0 := by
  rw [←L.wholeRhoEndCoordinate_point D A,L.wholeRhoIdentityPoint_unit D]
  change (L.stableTensorBasis D A).repr 0 j=0
  exact congrArg (fun v => v j) ((L.stableTensorBasis D A).repr.toLinearMap.map_zero)

variable [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance choIdentityKernelSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
local notation "Sₘ" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)
local notation "εₘ" => counit (A := A) Sₘ
local notation "Mₘ" => identityDifferential (A := A) Sₘ

/-- The same source counit is the whole formal-unit identity under the model map. -/
theorem wholeRhoIdentityPoint_counit :
    (εₘ).comp (L.smoothModelToWholeRhoCoordinateMap D m hm)=L.wholeRhoIdentityPoint D := by
  have h : L.wholeRhoNaivePoint D A
      ((εₘ).comp (L.smoothModelToWholeRhoCoordinateMap D m hm))=
        L.wholeRhoNaivePoint D A (L.wholeRhoIdentityPoint D) := by
    rw [←L.wholeRhoNaiveCoordinateMap_point D A,
      AlgHom.comp_assoc,L.smooth_model_toWholeRhoCoordinateMap_comparison D m hm]
    rw [←L.universalPoint_map D m εₘ,
      L.universalPoint_counit D m,L.wholeRhoIdentityPoint_naive D]
  have hu := L.unitMonoidMatrix_injective D A (congrArg NaiveOrthogonal.Point.matrix h)
  apply Ideal.Quotient.algHom_ext A
  apply (PrincipalOpen.pointEquiv (L.unitDeterminantPolynomial D)).injective
  apply Subtype.ext
  apply (L.unitCoordinatesEquiv D A).injective
  simpa only [PrincipalOpen.pointEquiv,Equiv.coe_fn_mk,L.wholeRhoFibrePointEquiv_val D A,
    L.unitOpenPointEquiv_val D A] using hu

/-- Identity differentials use coordinates with counit zero. -/
theorem smooth_model_endCoordinate_counit
    (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    εₘ (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))=0 := by
  have h := AlgHom.congr_fun (L.wholeRhoIdentityPoint_counit D m hm)
    (L.wholeRhoEndCoordinate D j)
  exact h.trans (L.wholeRhoIdentityPoint_coordinate D j)

/-- The source cotangent dual supplies integral stable-end coordinates linearly. -/
def cotangentTensorMap : (Mₘ →ₗ[A] A) →ₗ[A] L.stableEnd D := by
  let b : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) := L.smoothStageBasis (L.stabilizationIndex D)
  exact {
    toFun := fun ell => b.equivFun.symm (fun j => ell (IdentityDifferential.d Sₘ εₘ
      (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))))
    map_add' := fun ell eta => by
      apply b.equivFun.injective
      funext j
      simp only [LinearEquiv.map_add,LinearEquiv.apply_symm_apply,Pi.add_apply]
      rfl
    map_smul' := fun a ell => by
      apply b.equivFun.injective
      funext j
      simp only [LinearEquiv.map_smul,LinearEquiv.apply_symm_apply,Pi.smul_apply]
      rfl }

/-- Every basis coefficient is the coordinate differential evaluation. -/
theorem cotangentTensorMap_coordinates (ell : Mₘ →ₗ[A] A)
    (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    (L.smoothStageBasis (L.stabilizationIndex D)).repr
      (L.cotangentTensorMap D m hm ell) j=
        ell (IdentityDifferential.d Sₘ εₘ
          (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))) :=
  congrFun ((L.smoothStageBasis (L.stabilizationIndex D)).equivFun.apply_symm_apply _) j

/-- The source dual point has the epsilon tensor in the whole dictionary. -/
theorem cotangentTensorMap_epsilon (ell : Mₘ →ₗ[A] A) :
    (L.wholeRhoFibrePointEquiv D (DualNumber A)
      ((L.integralTangentDualCoordinates D m ell).comp
        (L.smoothModelToWholeRhoCoordinateMap D m hm))).val.val.val.snd=
      DualNumber.eps ⊗ₜ[A] L.cotangentTensorMap D m hm ell := by
  apply (L.stableTensorBasis D (DualNumber A)).repr.injective
  apply Finsupp.ext
  intro j
  rw [L.wholeRhoEndCoordinate_point D (DualNumber A)]
  let b : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) := L.smoothStageBasis (L.stabilizationIndex D)
  have hc : b.repr (L.cotangentTensorMap D m hm ell) j=
      ell (IdentityDifferential.d Sₘ εₘ
        (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))) :=
    L.cotangentTensorMap_coordinates D m hm ell j
  have hb : (L.stableTensorBasis D (DualNumber A)).repr
      (DualNumber.eps ⊗ₜ[A] L.cotangentTensorMap D m hm ell) j=
        ell (IdentityDifferential.d Sₘ εₘ
          (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))) •
            (DualNumber.eps : DualNumber A) :=
    (Module.Basis.baseChange_repr_tmul (DualNumber A) b DualNumber.eps
      (L.cotangentTensorMap D m hm ell) j).trans
        (congrArg (fun a : A => a • (DualNumber.eps : DualNumber A)) hc)
  rw [hb]
  apply TrivSqZeroExt.ext
  · change εₘ (L.smoothModelToWholeRhoCoordinateMap D m hm
        (L.wholeRhoEndCoordinate D j)) = _ *0
    rw [L.smooth_model_endCoordinate_counit D m hm,mul_zero]
  · change ell (IdentityDifferential.d Sₘ εₘ
      (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j)))=
      ell (IdentityDifferential.d Sₘ εₘ
        (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j)))*(1:A)
    exact (mul_one _).symm

/-- The entire Htilde equation gives psi-zero on the source tangent. -/
theorem cotangentTensorMap_psi_zero (ell : Mₘ →ₗ[A] A) :
    L.stablePsi D (L.cotangentTensorMap D m hm ell)=0 := by
  have hz := (L.wholeRhoFibrePointEquiv D (DualNumber A)
    ((L.integralTangentDualCoordinates D m ell).comp
      (L.smoothModelToWholeRhoCoordinateMap D m hm))).property
  change L.stableTensorRhoDifference D (DualNumber A)
    (L.wholeRhoFibrePointEquiv D (DualNumber A)
      ((L.integralTangentDualCoordinates D m ell).comp
        (L.smoothModelToWholeRhoCoordinateMap D m hm))).val.val.val.snd=0 at hz
  rw [L.cotangentTensorMap_epsilon D m hm] at hz
  change L.stableTensorPhi D (DualNumber A)
      (DualNumber.eps ⊗ₜ[A] L.cotangentTensorMap D m hm ell)+
    L.stableTensorPsi D (DualNumber A)
      (DualNumber.eps ⊗ₜ[A] L.cotangentTensorMap D m hm ell)=0 at hz
  rw [L.stableTensorPhi_tmul D (DualNumber A),
    L.stableTensorPsi_tmul D (DualNumber A),DualNumber.eps_mul_eps,
    TensorProduct.zero_tmul,zero_add] at hz
  have h := congrArg (fun C : DualNumber A ⊗[A] L.stableForms D =>
    TensorProduct.lid A (L.stableForms D)
      (TensorProduct.map (TrivSqZeroExt.sndHom A A) LinearMap.id C)) hz
  simpa only [TensorProduct.map_tmul,TrivSqZeroExt.sndHom_apply,LinearMap.id_apply,
    TensorProduct.lid_tmul,DualNumber.snd_eps,one_smul,map_zero] using h

/-- The full source tangent matrix is the same stable-end inclusion. -/
theorem cotangentTensorMap_matrix (ell : Mₘ →ₗ[A] A) :
    (L.cotangentTensorMap D m hm ell).val.val=L.identityDualMatrix D m ell := by
  let φ := L.integralTangentDualCoordinates D m ell
  have hp : L.wholeRhoNaivePoint D (DualNumber A)
      (φ.comp (L.smoothModelToWholeRhoCoordinateMap D m hm))=
        NaiveOrthogonal.Point.mapHom L.gram φ (L.universalPoint D m) := by
    rw [←L.wholeRhoNaiveCoordinateMap_point D (DualNumber A),AlgHom.comp_assoc,
      L.smooth_model_toWholeRhoCoordinateMap_comparison D m hm]
    exact (L.universalPoint_map D m φ).symm
  have h := congrArg NaiveOrthogonal.Point.matrix hp
  rw [L.wholeRhoNaivePoint_matrix D (DualNumber A),
    L.unitMonoidMatrix_coordinates D (DualNumber A),
    L.cotangentTensorMap_epsilon D m hm,
    L.stableTensorMatrix_tmul D (DualNumber A)] at h
  ext i j
  have he := congrArg TrivSqZeroExt.snd (congrFun (congrFun h i) j)
  have h1 : ((1 : Matrix (Fin n) (Fin n) (DualNumber A)) i j).snd=0 := by
    classical
    by_cases hij : i=j
    · subst j
      simp
    · simp [Matrix.one_apply,hij]
  have hv : (DualNumber.eps*(algebraMap A (DualNumber A)
      ((L.cotangentTensorMap D m hm ell).val.val i j))).snd=
        (L.cotangentTensorMap D m hm ell).val.val i j := by
    change (0:A)*0+1*((L.cotangentTensorMap D m hm ell).val.val i j)=
      (L.cotangentTensorMap D m hm ell).val.val i j
    rw [zero_mul,one_mul,zero_add]
  change ((1 : Matrix (Fin n) (Fin n) (DualNumber A)) i j).snd+
    (DualNumber.eps*algebraMap A (DualNumber A)
      ((L.cotangentTensorMap D m hm ell).val.val i j)).snd=
        L.identityDualMatrix D m ell i j at he
  rw [h1,hv,zero_add] at he
  exact he

/-- The identity cotangent dual maps to the same A-linear psi kernel. -/
def cotangentKernelMap : (Mₘ →ₗ[A] A) →ₗ[A] LinearMap.ker (L.stablePsi D) :=
  (L.cotangentTensorMap D m hm).codRestrict _
    (L.cotangentTensorMap_psi_zero D m hm)

/-- Its injectivity is the cotangent matrix injection, not a rank certificate. -/
theorem cotangentKernelMap_injective :
    Function.Injective (L.cotangentKernelMap D m hm) := by
  intro ell eta he
  apply L.identityDualMatrix_injective D m
  rw [←L.cotangentTensorMap_matrix D m hm ell,
    ←L.cotangentTensorMap_matrix D m hm eta]
  exact congrArg (fun v : LinearMap.ker (L.stablePsi D) => v.val.val.val) he

end LocalDensityMass.BasedLattice
