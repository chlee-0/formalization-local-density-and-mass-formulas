import LocalDensityMass.Foundations.Representations.AffineGaExtensionAction
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorAlgebra
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorScheme

/-! Whole tensor polynomial equivalence and base-polynomial
coordinate from the Ga extension kernel square.No trivialization input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineGaExtensionPolynomial
open AffineEtaleReduction AffineGaExtensionDescent AffineGaExtensionAction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance polynomialGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) R S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
abbrev Poly := MvPolynomial Unit S
abbrev Square := S ⊗[R] S

/-- The universal action by the polynomial variable. -/
def polynomialAction : S →ₐ[R] Poly S :=
  actionCoordinates R S i hk (IsScalarTower.toAlgHom R S (Poly S)) (MvPolynomial.X ())

def tensorToPolynomial : Square R S →ₐ[S] Poly S :=
  Algebra.TensorProduct.lift (Algebra.ofId S (Poly S)) (polynomialAction R S i hk)
    (fun _ _ => Commute.all _ _)

def polynomialToTensor : Poly S →ₐ[S] Square R S :=
  MvPolynomial.aeval fun _ : Unit => tensorDifference R S i hk

theorem tensorToPolynomial_restrict : (tensorToPolynomial R S i hk).restrictScalars R =
    Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R S (Poly S)) (polynomialAction R S i hk) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b => simp [tensorToPolynomial,Algebra.TensorProduct.productMap_apply_tmul]

theorem tensorToPolynomial_difference :
    tensorToPolynomial R S i hk (tensorDifference R S i hk) = MvPolynomial.X () := by
  change ((tensorToPolynomial R S i hk).restrictScalars R) (tensorDifference R S i hk) = _
  rw [tensorToPolynomial_restrict,tensorDifference_evaluate]
  exact scalarDifference_action R S i hk _ _

/-- Whole action naturality recovers the second universal tensor point. -/
theorem polynomialToTensor_action :
    ((polynomialToTensor R S i hk).restrictScalars R).comp (polynomialAction R S i hk) =
      (Algebra.TensorProduct.includeRight : S →ₐ[R] Square R S) := by
  let a : S →ₐ[R] Poly S := IsScalarTower.toAlgHom R S (Poly S)
  let g := polynomialToTensor R S i hk
  have hn := actionCoordinates_natural R S i hk (g.restrictScalars R) a (MvPolynomial.X ())
  have ha : (g.restrictScalars R).comp a =
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] Square R S) := by
    apply AlgHom.ext
    intro s
    exact g.commutes s
  have hx : g.restrictScalars R (MvPolynomial.X ()) = tensorDifference R S i hk := by
    simp [g,polynomialToTensor]
  rw [ha,hx] at hn
  change ((polynomialToTensor R S i hk).restrictScalars R).comp (polynomialAction R S i hk) =
    actionCoordinates R S i hk Algebra.TensorProduct.includeLeft
      (scalarDifference R S i hk Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight) at hn
  rw [action_scalarDifference] at hn
  exact hn

theorem polynomial_inverse :
    (tensorToPolynomial R S i hk).comp (polynomialToTensor R S i hk) = AlgHom.id S (Poly S) := by
  apply MvPolynomial.algHom_ext
  intro j
  cases j
  simp only [AlgHom.comp_apply,AlgHom.id_apply]
  rw [show polynomialToTensor R S i hk (MvPolynomial.X ()) = tensorDifference R S i hk by
    simp [polynomialToTensor]]
  exact tensorToPolynomial_difference R S i hk

theorem tensor_inverse :
    (polynomialToTensor R S i hk).comp (tensorToPolynomial R S i hk) = AlgHom.id S (Square R S) := by
  have hr (b : S) : polynomialToTensor R S i hk (polynomialAction R S i hk b) = 1 ⊗ₜ[R] b :=
    AlgHom.congr_fun (polynomialToTensor_action R S i hk) b
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [AlgHom.comp_apply,map_add,hz,hw]
  | tmul a b =>
    change polynomialToTensor R S i hk (algebraMap S (Poly S) a * polynomialAction R S i hk b) = a ⊗ₜ[R] b
    rw [map_mul,(polynomialToTensor R S i hk).commutes,hr]
    change (a ⊗ₜ[R] (1 : S)) * (1 ⊗ₜ[R] b) = a ⊗ₜ[R] b
    simp

/-- Both explicit whole inverse maps construct tensor-square equivalence. -/
def tensorPolynomialEquiv : Square R S ≃ₐ[S] Poly S :=
  AlgEquiv.ofBijective (tensorToPolynomial R S i hk) (by
    constructor
    · intro z w h
      have hh := congrArg (polynomialToTensor R S i hk) h
      change ((polynomialToTensor R S i hk).comp (tensorToPolynomial R S i hk)) z =
        ((polynomialToTensor R S i hk).comp (tensorToPolynomial R S i hk)) w at hh
      simpa only [tensor_inverse,AlgHom.id_apply] using hh
    · intro p
      exact ⟨polynomialToTensor R S i hk p,AlgHom.congr_fun (polynomial_inverse R S i hk) p⟩)

theorem tensorPolynomialEquiv_symm_X :
    (tensorPolynomialEquiv R S i hk).symm (MvPolynomial.X ()) = tensorDifference R S i hk := by
  apply (tensorPolynomialEquiv R S i hk).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (tensorToPolynomial_difference R S i hk).symm

/-- The same descended difference coordinate is a polynomial coordinate. -/
theorem coordinate_bijective [Module.FaithfullyFlat R S] (s : S)
    (hs : tensorDifference R S i hk = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1) :
    Function.Bijective (MvPolynomial.aeval (R := R) fun _ : Unit => s) := by
  apply AffineAdditiveTorsorAlgebra.polynomial_coordinate_of_boundary R S
    (tensorPolynomialEquiv R S i hk) s
  rw [tensorPolynomialEquiv_symm_X]
  exact hs

/-- Coordinate/whole boundary and bijectivity. No supplied coordinate or torsor equivalence. -/
theorem exists_polynomial_coordinate [Module.FaithfullyFlat R S] :
    ∃ s : S, tensorDifference R S i hk = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1 ∧
      Function.Bijective (MvPolynomial.aeval (R := R) fun _ : Unit => s) := by
  obtain ⟨s,hs⟩ := exists_difference_coordinate R S i hk
  exact ⟨s,hs,coordinate_bijective R S i hk s hs⟩

def coordinate [Module.FaithfullyFlat R S] : S := Classical.choose (exists_polynomial_coordinate R S i hk)

theorem coordinate_boundary [Module.FaithfullyFlat R S] :
    tensorDifference R S i hk = 1 ⊗ₜ[R] coordinate R S i hk - coordinate R S i hk ⊗ₜ[R] 1 :=
  (Classical.choose_spec (exists_polynomial_coordinate R S i hk)).1

def polynomialIso [Module.FaithfullyFlat R S] : MvPolynomial Unit R ≃ₐ[R] S :=
  AlgEquiv.ofBijective (MvPolynomial.aeval fun _ : Unit => coordinate R S i hk)
    (Classical.choose_spec (exists_polynomial_coordinate R S i hk)).2

/-- Underlying scheme trivialization over same affine quotient Spec R. -/
def additiveSchemeIso [Module.FaithfullyFlat R S] :
    affine (A := R) S ≅ AdditiveGroupScheme.object R :=
  AffineAdditiveTorsorScheme.affineIso R
    ((AffineAdditiveTorsorScheme.unitPolynomialEquiv R).symm.trans (polynomialIso R S i hk))

theorem additiveSchemeIso_projection [Module.FaithfullyFlat R S] :
    (additiveSchemeIso R S i hk).hom.left ≫ (AdditiveGroupScheme.object R).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := (additiveSchemeIso R S i hk).hom.w

theorem additiveSchemeIso_inverse_projection [Module.FaithfullyFlat R S] :
    (additiveSchemeIso R S i hk).inv.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      (AdditiveGroupScheme.object R).hom := (additiveSchemeIso R S i hk).inv.w

end LocalDensityMass.AffineGaExtensionPolynomial
