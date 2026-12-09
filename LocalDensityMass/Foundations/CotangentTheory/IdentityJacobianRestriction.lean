import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianChart
import LocalDensityMass.Geometry.Smoothening.AffineCotangentSheaf
import Mathlib.RingTheory.OrzechProperty

/-! Differential restriction along the same minor-localized center.
The comparison is constructed from Kähler functoriality and localization;
finite free frames will identify it over arbitrary residue algebras. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.DifferentialRestriction
universe u
variable (A E S T : Type u) [CommRing A] [CommRing E] [CommRing S] [CommRing T]
variable [Algebra A E] [Algebra A S] [Algebra E S] [IsScalarTower A E S]
variable [Algebra E T] [Algebra S T] [IsScalarTower E S T]

/-- The literal cotangent comparison after restriction to a scalar target. -/
def map : T ⊗[E] Ω[E⁄A] →ₗ[T] T ⊗[S] Ω[S⁄A] :=
  (KaehlerDifferential.mapBaseChange A E S).baseChange T ∘ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange E S T T Ω[E⁄A]).symm.toLinearMap

theorem map_surjective (hs : Function.Surjective (algebraMap E S)) :
    Function.Surjective (map A E S T) :=
  (LinearMap.lTensor_surjective T (KaehlerDifferential.mapBaseChange_surjective A E S hs)).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange E S T T Ω[E⁄A]).symm.surjective

@[simp] theorem map_tmul_D (t : T) (x : E) :
    map A E S T (t ⊗ₜ[E] KaehlerDifferential.D A E x) =
      t ⊗ₜ[S] KaehlerDifferential.D A S (algebraMap E S x) := by
  change (KaehlerDifferential.mapBaseChange A E S).baseChange T
    (t ⊗ₜ[S] ((1 : S) ⊗ₜ[E] KaehlerDifferential.D A E x)) = _
  rw [LinearMap.baseChange_tmul, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]


variable [Algebra.FormallyEtale E S]

/-- The derived étale cotangent identification retains the scalar maps. -/
def etaleEquiv : T ⊗[S] Ω[S⁄A] ≃ₗ[T] T ⊗[E] Ω[E⁄A] :=
  ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A E S).symm.baseChange S T _ _).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange E S T T Ω[E⁄A])

@[simp] theorem etaleEquiv_tmul_D (t : T) (x : E) :
    etaleEquiv A E S T (t ⊗ₜ[S] KaehlerDifferential.D A S (algebraMap E S x)) =
      t ⊗ₜ[E] KaehlerDifferential.D A E x := by
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange E S T T Ω[E⁄A])
    (t ⊗ₜ[S] (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A E S).symm
      (KaehlerDifferential.D A S (algebraMap E S x))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
end LocalDensityMass.DifferentialRestriction

namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (T : Type u) [CommRing T] [Algebra A T] [Algebra B T] [IsScalarTower A B T]
variable (ht : IsUnit (algebraMap B T (quotientMap G a (minorImage G a c))))

/-- The scalar point extends to the same minor localization. -/
def localizedPoint : Initial G a c →ₐ[A] T :=
  IsLocalization.liftAlgHom
    (M := Submonoid.powers (quotientMap G a (minorImage G a c)))
    (f := IsScalarTower.toAlgHom A B T) (by
      rintro ⟨_, j, rfl⟩
      change IsUnit (algebraMap B T ((quotientMap G a (minorImage G a c)) ^ j))
      rw [map_pow]
      exact ht.pow j)

@[simp] theorem localizedPoint_apply (x : B) :
    localizedPoint G a c T ht (algebraMap B (Initial G a c) x) = algebraMap B T x :=
  IsLocalization.lift_eq _ _

/-- The ambient scalar point is the same localized comparison composite. -/
def ambientPoint : Ambient G a c →ₐ[A] T :=
  (localizedPoint G a c T ht).comp (comparison G a c)

@[simp] theorem ambientPoint_polynomial (f : G.Ring) :
    ambientPoint G a c T ht
      (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f)) =
      algebraMap B T (MvPolynomial.aeval G.val f) := by
  change localizedPoint G a c T ht (comparison G a c _) = _
  rw [comparison_mk, localizedPoint_apply]

/-- Ambient differentials restricted along the extended scalar point. -/
def RestrictedAmbient : Type u :=
  letI := (ambientPoint G a c T ht).toAlgebra
  T ⊗[Ambient G a c] Ω[Ambient G a c⁄A]

instance restrictedAmbientAddCommGroup : AddCommGroup (RestrictedAmbient G a c T ht) := by
  unfold RestrictedAmbient
  infer_instance

instance restrictedAmbientModule : Module T (RestrictedAmbient G a c T ht) := by
  unfold RestrictedAmbient
  infer_instance

/-- The map is chart functoriality followed by the derived localization equivalence. No differential comparison certificate is supplied. -/
def restrictionMap : RestrictedAmbient G a c T ht →ₗ[T] T ⊗[B] Ω[B⁄A] := by
  letI : Algebra (Initial G a c) T := (localizedPoint G a c T ht).toAlgebra
  letI : Algebra (Ambient G a c) (Initial G a c) := (comparison G a c).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Initial G a c) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) T := (ambientPoint G a c T ht).toAlgebra
  letI : IsScalarTower (Ambient G a c) (Initial G a c) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B (Initial G a c) T := IsScalarTower.of_algebraMap_eq' (by
    ext x; exact (localizedPoint_apply G a c T ht x).symm)
  letI : Algebra.FormallyEtale B (Initial G a c) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (quotientMap G a (minorImage G a c)))
  exact (DifferentialRestriction.etaleEquiv A B (Initial G a c) T).toLinearMap ∘ₗ
    DifferentialRestriction.map A (Ambient G a c) (Initial G a c) T

theorem restrictionMap_surjective : Function.Surjective (restrictionMap G a c T ht) := by
  letI : Algebra (Initial G a c) T := (localizedPoint G a c T ht).toAlgebra
  letI : Algebra (Ambient G a c) (Initial G a c) := (comparison G a c).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Initial G a c) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) T := (ambientPoint G a c T ht).toAlgebra
  letI : IsScalarTower (Ambient G a c) (Initial G a c) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B (Initial G a c) T := IsScalarTower.of_algebraMap_eq' (by
    ext x; exact (localizedPoint_apply G a c T ht x).symm)
  letI : Algebra.FormallyEtale B (Initial G a c) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (quotientMap G a (minorImage G a c)))
  unfold restrictionMap
  exact (DifferentialRestriction.etaleEquiv A B (Initial G a c) T).surjective.comp
    (DifferentialRestriction.map_surjective A (Ambient G a c) (Initial G a c) T
      (comparison_surjective G a c))

/-- The restriction is the polynomial differential comparison. -/
theorem restrictionMap_polynomial (t : T) (f : G.Ring) :
    letI : Algebra (Ambient G a c) T := (ambientPoint G a c T ht).toAlgebra
    restrictionMap G a c T ht
      (t ⊗ₜ[Ambient G a c] KaehlerDifferential.D A (Ambient G a c)
        (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f))) =
      t ⊗ₜ[B] KaehlerDifferential.D A B (MvPolynomial.aeval G.val f) := by
  letI : Algebra (Initial G a c) T := (localizedPoint G a c T ht).toAlgebra
  letI : Algebra (Ambient G a c) (Initial G a c) := (comparison G a c).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Initial G a c) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) T := (ambientPoint G a c T ht).toAlgebra
  letI : IsScalarTower (Ambient G a c) (Initial G a c) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B (Initial G a c) T := IsScalarTower.of_algebraMap_eq' (by
    ext x; exact (localizedPoint_apply G a c T ht x).symm)
  letI : Algebra.FormallyEtale B (Initial G a c) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (quotientMap G a (minorImage G a c)))
  change DifferentialRestriction.etaleEquiv A B (Initial G a c) T
    (DifferentialRestriction.map A (Ambient G a c) (Initial G a c) T
      (t ⊗ₜ[Ambient G a c] KaehlerDifferential.D A (Ambient G a c)
        (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f)))) = _
  have hm := DifferentialRestriction.map_tmul_D A (Ambient G a c) (Initial G a c) T t
    (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f))
  refine (congrArg (DifferentialRestriction.etaleEquiv A B (Initial G a c) T) hm).trans ?_
  change DifferentialRestriction.etaleEquiv A B (Initial G a c) T
    (t ⊗ₜ[Initial G a c] KaehlerDifferential.D A (Initial G a c)
      (comparison G a c (algebraMap (Quotient G a) (Ambient G a c) (Ideal.Quotient.mk _ f)))) = _
  rw [comparison_mk]
  exact DifferentialRestriction.etaleEquiv_tmul_D A B (Initial G a c) T t (MvPolynomial.aeval G.val f)

/-- The differential of an ambient coordinate at the restricted point. -/
def restrictedDifferential (x : Ambient G a c) : RestrictedAmbient G a c T ht :=
  letI := (ambientPoint G a c T ht).toAlgebra
  (1 : T) ⊗ₜ[Ambient G a c] KaehlerDifferential.D A (Ambient G a c) x

/-- Every group equation has zero image under the real restricted map. -/
theorem restrictionMap_kernel (x : Ambient G a c) (hx : comparison G a c x = 0) :
    restrictionMap G a c T ht (restrictedDifferential G a c T ht x) = 0 := by
  letI : Algebra (Initial G a c) T := (localizedPoint G a c T ht).toAlgebra
  letI : Algebra (Ambient G a c) (Initial G a c) := (comparison G a c).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Initial G a c) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) T := (ambientPoint G a c T ht).toAlgebra
  letI : IsScalarTower (Ambient G a c) (Initial G a c) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B (Initial G a c) T := IsScalarTower.of_algebraMap_eq' (by
    ext x; exact (localizedPoint_apply G a c T ht x).symm)
  letI : Algebra.FormallyEtale B (Initial G a c) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (quotientMap G a (minorImage G a c)))
  change DifferentialRestriction.etaleEquiv A B (Initial G a c) T
    (DifferentialRestriction.map A (Ambient G a c) (Initial G a c) T
      ((1 : T) ⊗ₜ[Ambient G a c] KaehlerDifferential.D A (Ambient G a c) x)) = _
  have hm := DifferentialRestriction.map_tmul_D A (Ambient G a c) (Initial G a c) T 1 x
  refine (congrArg (DifferentialRestriction.etaleEquiv A B (Initial G a c) T) hm).trans ?_
  change DifferentialRestriction.etaleEquiv A B (Initial G a c) T
    ((1 : T) ⊗ₜ[Initial G a c] KaehlerDifferential.D A (Initial G a c) (comparison G a c x)) = _
  have hd : KaehlerDifferential.D A (Initial G a c) (comparison G a c x) = 0 :=
    (congrArg (KaehlerDifferential.D A (Initial G a c)) hx).trans
      (map_zero (KaehlerDifferential.D A (Initial G a c)))
  have hz : (1 : T) ⊗ₜ[Initial G a c]
      KaehlerDifferential.D A (Initial G a c) (comparison G a c x) = 0 :=
    (congrArg (fun z : Ω[Initial G a c⁄A] => (1 : T) ⊗ₜ[Initial G a c] z) hd).trans
      (TensorProduct.tmul_zero (R := Initial G a c) Ω[Initial G a c⁄A] (1 : T))
  exact (congrArg (DifferentialRestriction.etaleEquiv A B (Initial G a c) T) hz).trans
    (map_zero (DifferentialRestriction.etaleEquiv A B (Initial G a c) T))

/-- The smooth ambient coordinate basis restricts along the point. -/
def restrictedAmbientBasis :
    Module.Basis ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))
      T (RestrictedAmbient G a c T ht) := by
  letI : Algebra (Ambient G a c) T := (ambientPoint G a c T ht).toAlgebra
  exact (ambientDifferentialBasis G a c).baseChange T

variable (k : Type u) [Field k] [Algebra A k] [Algebra k T] [IsScalarTower A k T]
variable [CategoryTheory.GrpObj (affine (A := A) B)] [Algebra.FiniteType A B]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Ambient and invariant group frames identify the real comparison
on every residue target where the same minor is invertible. The rank equality
is explicit here and derived from the selected Jacobian in source consumers. -/
theorem restrictionMap_bijective
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N) :
    Function.Bijective (restrictionMap G a c T ht) := by
  classical
  let I := ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))
  let J := residueIdentityIndex (A := A) B k
  let β := restrictedAmbientBasis G a c T ht
  let γ := residueDifferentialBasis (A := A) B k T
  have hi : Fintype.card I = N - s := by
    simp only [I, Fintype.card_compl_set,
      Set.card_range_of_injective (ambientPresentation G a c).map_inj,
      Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_sub_add_left]
  have hj : Fintype.card J = Module.finrank k (k ⊗[A] identityDifferential (A := A) B) :=
    (Module.finrank_eq_card_basis (Module.Free.chooseBasis k
      (k ⊗[A] identityDifferential (A := A) B))).symm
  have hc : Fintype.card I = Fintype.card J := by
    rw [hi, hj, ← hr, Nat.add_sub_cancel_left]
  let e := β.equiv γ (Fintype.equivOfCardEq hc)
  have hs := restrictionMap_surjective G a c T ht
  exact ⟨OrzechProperty.injective_of_surjective_of_injective e.toLinearMap
    (restrictionMap G a c T ht) e.injective hs, hs⟩

/-- The chart comparison detects zero differentials for all kernel
relations along the residue target. This is still a first-order assertion. -/
theorem restrictedDifferential_kernel_zero
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : Ambient G a c) (hx : comparison G a c x = 0) :
    restrictedDifferential G a c T ht x = 0 := by
  apply (restrictionMap_bijective G a c T ht k hr).injective
  rw [restrictionMap_kernel G a c T ht x hx, map_zero]

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K]
local instance centerCommRing : CommRing (DescendedCenterRing (A := A) B k K) :=
  Ideal.Quotient.commRing _

/-- The same polynomial minor evaluated at the contracted-center point. -/
def minor : DescendedCenterRing (A := A) B k K :=
  coordinates B (Descended.universalPoint (A := A) B k K) (quotientMap G a (minorImage G a c))

/-- The open contracted center used by the minor-localized charts. -/
abbrev Localized := Localization.Away (minor G a c k K)

/-- Coordinates at the same localized contracted-center point. -/
def point : B →ₐ[A] Localized G a c k K :=
  (IsScalarTower.toAlgHom A (DescendedCenterRing (A := A) B k K) (Localized G a c k K)).comp
    (coordinates B (Descended.universalPoint (A := A) B k K))

@[simp] theorem point_apply (x : B) :
    point G a c k K x =
      algebraMap (DescendedCenterRing (A := A) B k K) (Localized G a c k K)
        (coordinates B (Descended.universalPoint (A := A) B k K) x) := rfl

/-- Inverting the same center minor derives the needed unit value. -/
theorem minor_unit : IsUnit (point G a c k K (quotientMap G a (minorImage G a c))) :=
  IsLocalization.Away.algebraMap_isUnit (minor G a c k K)

/-- The ambient differentials restricted to the localized contracted center. -/
def AmbientModule : Type u :=
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  RestrictedAmbient G a c (Localized G a c k K) (minor_unit G a c k K)

instance ambientModuleAddCommGroup : AddCommGroup (AmbientModule G a c k K) := by
  unfold AmbientModule
  infer_instance

instance ambientModuleModule : Module (Localized G a c k K) (AmbientModule G a c k K) := by
  unfold AmbientModule
  infer_instance

/-- The same group differentials restricted to that center. -/
def CenterModule : Type u :=
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  Localized G a c k K ⊗[B] Ω[B⁄A]

instance originalModuleAddCommGroup : AddCommGroup (CenterModule G a c k K) := by
  unfold CenterModule
  infer_instance

instance originalModuleModule : Module (Localized G a c k K) (CenterModule G a c k K) := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  dsimp only [CenterModule]
  exact TensorProduct.leftModule (R := B) (R'' := Localized G a c k K)
    (M := Localized G a c k K) (N := Ω[B⁄A])

variable [Algebra.FiniteType A B]

/-- The differential comparison over the same localized contracted center. -/
def map : AmbientModule G a c k K →ₗ[Localized G a c k K] CenterModule G a c k K := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  exact restrictionMap G a c (Localized G a c k K) (minor_unit G a c k K)

/-- The invariant frame and ambient basis identify this real center map.
Its only extra mathematical premise is the explicit equation-count rank balance;
the source supplies it from its Jacobian. -/
theorem map_bijective
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N) :
    Function.Bijective (map G a c k K) := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  exact restrictionMap_bijective G a c (Localized G a c k K) (minor_unit G a c k K) k hr

/-- This equivalence is induced by the center differential comparison. -/
def equiv (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N) :
    AmbientModule G a c k K ≃ₗ[Localized G a c k K] CenterModule G a c k K :=
  LinearEquiv.ofBijective (map G a c k K) (map_bijective G a c k K hr)

@[simp] theorem equiv_apply
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : AmbientModule G a c k K) : equiv G a c k K hr x = map G a c k K x := rfl
/-- Ambient coordinate differentiation restricted to the same open center. -/
def d (x : Ambient G a c) : AmbientModule G a c k K := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  exact restrictedDifferential G a c (Localized G a c k K) (minor_unit G a c k K) x

/-- Every kernel equation has zero restricted differential over the
same localized center, not merely at the identity point. -/
theorem d_kernel_zero
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : Ambient G a c) (hx : comparison G a c x = 0) : d G a c k K x = 0 := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  exact restrictedDifferential_kernel_zero G a c (Localized G a c k K)
    (minor_unit G a c k K) k hr x hx

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage derives the same localized-center differential
identification, rather than only an identity-point comparison. -/
theorem geometricDilatationStage_identityJacobian_centerRestriction
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))) ∧
      Algebra.Smooth A (Ambient G a c) ∧
      Function.Bijective (Center.map G a c κ (AlgebraicClosure κ)) ∧
      (∀ x : Ambient G a c, comparison G a c x = 0 →
        Center.d G a c κ (AlgebraicClosure κ) x = 0) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hu, hr⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  exact ⟨r, a, c, hu, ambient_smooth G a c, Center.map_bijective G a c κ (AlgebraicClosure κ) hr,
    fun x hx => Center.d_kernel_zero G a c κ (AlgebraicClosure κ) hr x hx⟩
end LocalDensityMass.BasedLattice
