import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianMinor
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! Selected-equation ambient charts. Both the ambient quotient and the
algebra are localized at the same polynomial minor image. -/
noncomputable section
namespace LocalDensityMass.IdentityJacobianChart
open IdentityPresentationJacobian IdentityJacobianMinor
universe u v
variable {A : Type u} [CommRing A] {R : Type v} [CommRing R] [Algebra A R]
variable {n r : ℕ} (G : Algebra.Generators A R (Fin n)) [IsNoetherianRing A]
variable (a : Fin r ↪ Fin (equations G).1) (c : Fin r ↪ Fin n)

/-- Only the selected defining equations are imposed. -/
def selectedIdeal : Ideal G.Ring := Ideal.span (Set.range (fun i => (equation G (a i)).val))
abbrev Quotient := G.Ring ⧸ selectedIdeal G a

/-- The generator map factors through the selected-equation quotient. -/
def quotientMap : Quotient G a →ₐ[A] R :=
  Ideal.Quotient.liftₐ (selectedIdeal G a) (MvPolynomial.aeval G.val) (by
    intro f hf
    have hle : selectedIdeal G a ≤ G.ker := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact (equation G (a i)).property)
    rw [G.ker_eq_ker_aeval_val] at hle
    exact hle hf)

@[simp] theorem quotientMap_mk (f : G.Ring) :
    quotientMap G a (Ideal.Quotient.mk (selectedIdeal G a) f) = MvPolynomial.aeval G.val f := rfl

theorem quotientMap_surjective : Function.Surjective (quotientMap G a) := by
  intro x
  obtain ⟨f, hf⟩ := G.aeval_val_surjective x
  exact ⟨Ideal.Quotient.mk _ f, hf⟩

/-- Same polynomial minor in the selected-equation quotient. -/
def minorImage : Quotient G a := Ideal.Quotient.mk _ (polynomialMinor G a c)
abbrev Ambient := Localization.Away (minorImage G a c)
/-- Same minor image in the group algebra, rather than a global unit. -/
abbrev Initial := Localization.Away (quotientMap G a (minorImage G a c))

/-- The two localized charts retain the quotient map. -/
def comparison : Ambient G a c →ₐ[A] Initial G a c :=
  IsLocalization.Away.mapₐ _ _ (quotientMap G a) (minorImage G a c)

@[simp] theorem comparison_mk (f : G.Ring) :
    comparison G a c (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f)) =
      algebraMap R (Initial G a c) (MvPolynomial.aeval G.val f) := by
  change IsLocalization.Away.map _ _ (quotientMap G a).toRingHom (minorImage G a c)
    (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f)) = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

theorem comparison_surjective : Function.Surjective (comparison G a c) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective _ (quotientMap_surjective G a)

/-- The naive presentation's Jacobian is the literal selected minor; the matrix
orientation is transposed, so its determinant is unchanged. -/
theorem naive_jacobian :
    (Algebra.PreSubmersivePresentation.naive (v := fun i => (equation G (a i)).val)
      c c.injective).jacobian = minorImage G a c := by
  classical
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (polynomialMinor G a c)
  apply congrArg (Ideal.Quotient.mk (selectedIdeal G a))
  rw [polynomialMinor]
  have h : (Algebra.PreSubmersivePresentation.naive
      (v := fun i => (equation G (a i)).val) c c.injective).jacobiMatrix =
      Matrix.transpose (fun i j => MvPolynomial.pderiv (c j) (equation G (a i)).val :
        Matrix (Fin r) (Fin r) G.Ring) := by
    ext i j : 1
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    rfl
  exact (congrArg Matrix.det h).trans (Matrix.det_transpose _)

/-- The quotient followed by minor localization has a submersive presentation. -/
def ambientPresentation : Algebra.SubmersivePresentation A (Ambient G a c)
    (Unit ⊕ Fin n) (Unit ⊕ Fin r) := by
  letI : IsScalarTower A (Quotient G a) (Ambient G a c) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := Quotient G a)
      (A := Ambient G a c) (fun _ => rfl)
  let P : Algebra.PreSubmersivePresentation A (Quotient G a) (Fin n) (Fin r) :=
    Algebra.PreSubmersivePresentation.naive
      (v := fun i => (equation G (a i)).val) c c.injective
  let Q : Algebra.PreSubmersivePresentation (Quotient G a) (Ambient G a c) Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway
      (Ambient G a c) (minorImage G a c)
  let S : Algebra.SubmersivePresentation A (Ambient G a c)
      (Unit ⊕ Fin n) (Unit ⊕ Fin r) := {
    toPreSubmersivePresentation := Q.comp P
    jacobian_isUnit := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.smul_def]
      have hp : P.jacobian = minorImage G a c := naive_jacobian G a c
      rw [hp]
      have hq : Q.jacobian = algebraMap (Quotient G a) (Ambient G a c)
          (minorImage G a c) := Algebra.PreSubmersivePresentation.localizationAway_jacobian _
      rw [hq]
      exact (IsLocalization.Away.algebraMap_isUnit (minorImage G a c)).mul
        (IsLocalization.Away.algebraMap_isUnit (minorImage G a c)) }
  exact S

/-- Inverting the minor makes the selected-equation ambient standard smooth. -/
theorem ambient_standardSmooth : Algebra.IsStandardSmooth A (Ambient G a c) :=
  (ambientPresentation G a c).isStandardSmooth

/-- The localization adds one generator and one relation, retaining dimension n-r. -/
theorem ambient_relativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension (n - r) A (Ambient G a c) := by
  apply (ambientPresentation G a c).isStandardSmoothOfRelativeDimension
  simp [Algebra.Presentation.dimension, Nat.card_eq_fintype_card, Nat.add_sub_add_left]

/-- Complementary presentation coordinates give a differential basis. -/
def ambientDifferentialBasis :
    Module.Basis ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin n))
      (Ambient G a c) Ω[Ambient G a c⁄A] :=
  (ambientPresentation G a c).basisKaehler

@[simp] theorem ambientDifferentialBasis_apply
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin n))) :
    ambientDifferentialBasis G a c i =
      KaehlerDifferential.D A (Ambient G a c) ((ambientPresentation G a c).val i) :=
  (ambientPresentation G a c).basisKaehler_apply i

theorem ambient_smooth : Algebra.Smooth A (Ambient G a c) := by
  letI := ambient_standardSmooth G a c
  infer_instance

/-- Spec of the ambient algebra has a smooth A-projection. -/
theorem ambient_projection_smooth :
    AlgebraicGeometry.Smooth (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap A (Ambient G a c)))) := by
  apply (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (ambient_smooth G a c)

/-- An augmentation extends to the chart exactly when its minor
value is a unit. Stages derive this unit rather than supplying it. -/
def localizedAugmentation (ε : R →ₐ[A] A)
    (hε : IsUnit (ε (quotientMap G a (minorImage G a c)))) : Initial G a c →ₐ[A] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (quotientMap G a (minorImage G a c)))
    (f := ε) (by
      rintro ⟨_, j, rfl⟩
      simpa only [map_pow] using hε.pow j)

@[simp] theorem localizedAugmentation_apply (ε : R →ₐ[A] A)
    (hε : IsUnit (ε (quotientMap G a (minorImage G a c)))) (x : R) :
    localizedAugmentation G a c ε hε (algebraMap R (Initial G a c) x) = ε x := by
  exact IsLocalization.lift_eq _ _

/-- Both charts retain the same augmentation on every polynomial. -/
theorem ambientAugmentation_apply (ε : R →ₐ[A] A)
    (hε : IsUnit (ε (quotientMap G a (minorImage G a c)))) (f : G.Ring) :
    ((localizedAugmentation G a c ε hε).comp (comparison G a c))
      (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f)) =
      ε (MvPolynomial.aeval G.val f) := by
  change localizedAugmentation G a c ε hε (comparison G a c _) = _
  rw [comparison_mk, localizedAugmentation_apply]

section Differential
open AffineEtaleReduction
variable {B : Type u} [CommRing B] [Algebra A B]
variable {N s : ℕ} (H : Algebra.Generators A B (Fin N))
  (b : Fin s ↪ Fin (equations H).1) (d : Fin s ↪ Fin N)
  (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap H b (minorImage H b d))))

/-- The chart differential uses the two derived compatible augmentations. -/
def comparisonDifferential :
    IdentityDifferential.Module (Ambient H b d)
        ((localizedAugmentation H b d ε hε).comp (comparison H b d)) →ₗ[A]
      IdentityDifferential.Module (Initial H b d) (localizedAugmentation H b d ε hε) :=
  IdentityDifferential.map _ _ _ (comparison H b d) rfl

/-- The differential comparison retains the polynomial coordinates. -/
theorem comparisonDifferential_d (f : H.Ring) :
    comparisonDifferential H b d ε hε
      (IdentityDifferential.d (Ambient H b d)
        ((localizedAugmentation H b d ε hε).comp (comparison H b d))
        (algebraMap (Quotient H b) (Ambient H b d) (Ideal.Quotient.mk _ f))) =
      IdentityDifferential.d (Initial H b d) (localizedAugmentation H b d ε hε)
        (algebraMap B (Initial H b d) (MvPolynomial.aeval H.val f)) := by
  rw [comparisonDifferential, IdentityDifferential.map_d, comparison_mk]
end Differential

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
open scoped TensorProduct
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage has a smooth selected-equation ambient chart
mapping onto the same minor localization of that stage, and its counit extends. -/
theorem geometricDilatationStage_identityJacobian_chart
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := L.geometricDilatationStage D m
    letI : Algebra B.carrier κ := (scalarIdentityPoint (A := A) B.carrier κ).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      LinearIndependent κ (fun i => row G κ (a i)) ∧
      Submodule.span κ (Set.range (fun i => row G κ (a i))) = LinearMap.ker (differential G κ) ∧
      IsUnit (counit (A := A) B.carrier (MvPolynomial.aeval G.val (polynomialMinor G a c))) ∧
      Algebra.Smooth A (Ambient G a c) ∧
      Algebra.IsStandardSmoothOfRelativeDimension
        (Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier)) A (Ambient G a c) ∧
      Function.Surjective (comparison G a c) ∧
      (∃ ε : Initial G a c →ₐ[A] A,
        ∀ x : B.carrier, ε (algebraMap B.carrier (Initial G a c) x) = counit (A := A) B.carrier x) ∧
      r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
        (SmoothCenterPresentation.finiteGenerators A B.carrier).1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let B := L.geometricDilatationStage D m
  letI : Algebra B.carrier κ := (scalarIdentityPoint (A := A) B.carrier κ).toAlgebra
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, ha, hs, hu, hr⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hd : (SmoothCenterPresentation.finiteGenerators A B.carrier).1 - r =
      Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) := by
    rw [← hr, Nat.add_sub_cancel_left]
  have hdim := ambient_relativeDimension G a c
  rw [hd] at hdim
  refine ⟨r, a, c, ha, hs, hu, ambient_smooth G a c, hdim,
    comparison_surjective G a c, ?_, hr⟩
  have hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))) := hu
  exact ⟨localizedAugmentation G a c (counit (A := A) B.carrier) hε,
    localizedAugmentation_apply G a c (counit (A := A) B.carrier) hε⟩

end LocalDensityMass.BasedLattice

/-! Canonical instance terms for the chart rings. Modules keep their own local instance names, but
each local instance is this same constant, so terms from different modules agree after one
unfolding step in the kernel. -/
namespace LocalDensityMass.IdentityJacobianChart.Canonical
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u

/-- Noetherianity of a Dedekind domain as one constant applied to the section variables. Its
proof terms have atomic arguments, so definitions do not abstract them into `_proof_n` constants
and the chart types built in definitions and theorems stay syntactically equal. -/
instance (priority := high) dedekindNoetherian {A : Type u} [CommRing A] [IsDedekindDomain A] :
    IsNoetherianRing A :=
  IsDedekindRing.toIsNoetherian

section Closure
variable {A : Type u} [CommRing A] (k : Type u) [Field k] [Algebra A k]

/-- The algebraic closure of the residue field as an `A`-algebra through `k`. -/
@[reducible] def closureAlgebra : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
attribute [local instance] closureAlgebra
/-- The residue field acting on its algebraic closure. -/
@[reducible] def closureAlgebraK : Algebra k (AlgebraicClosure k) := AlgebraicClosure.instAlgebra k
attribute [local instance] closureAlgebraK
/-- Scalar action of `A` on the algebraic closure. -/
@[reducible] def closureSMulA : SMul A (AlgebraicClosure k) := Algebra.toSMul
attribute [local instance] closureSMulA
/-- Scalar action of `k` on the algebraic closure. -/
@[reducible] def closureSMulk : SMul k (AlgebraicClosure k) := Algebra.toSMul
attribute [local instance] closureSMulk
/-- The scalar tower `A → k → AlgebraicClosure k`. -/
theorem closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
end Closure

section Chart
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)

/-- The selected-equation quotient ring. -/
@[reducible] def quotientCommRing : CommRing (Quotient G a) := Ideal.Quotient.commRing _
attribute [local instance] quotientCommRing
/-- The ambient chart ring. -/
@[reducible] def ambientCommRing : CommRing (Ambient G a c) :=
  inferInstanceAs (CommRing (Localization.Away (minorImage G a c)))
end Chart

section Center
variable {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] [Algebra A k]
attribute [local instance] closureAlgebra closureAlgebraK closureSMulA closureSMulk closureTower

/-- The descended center ring over the algebraic closure. -/
@[reducible] def centerCommRing :
    CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  Ideal.Quotient.commRing _
attribute [local instance] centerCommRing
/-- Left multiplication on the descended center ring. -/
@[reducible] def centerSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) := ⟨(· * ·)⟩
attribute [local instance] centerSMul
/-- The descended center ring as a module over itself (action). -/
@[reducible] def centerDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  (Semiring.toModule : Module _ _).toDistribMulAction
attribute [local instance] centerDistrib
/-- The descended center ring as a module over itself. -/
@[reducible] def centerModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) := Semiring.toModule
end Center

end LocalDensityMass.IdentityJacobianChart.Canonical
