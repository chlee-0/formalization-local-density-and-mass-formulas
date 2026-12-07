import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianRestriction

/-! The residue ambient chart and its conormal square test over the
same localized contracted center. No lift-density or integral square assertion
is encoded in the residue construction. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SpecialFiberConormal
attribute [local instance] Algebra.TensorProduct.rightAlgebra
universe u
variable (A k E T : Type u) [CommRing A] [CommRing k] [CommRing E] [CommRing T]
variable [Algebra A k] [Algebra A E] [Algebra A T] [Algebra k T]
  [IsScalarTower A k T] [Algebra E T] [IsScalarTower A E T]

/-- The residue scalar extension of the ambient point. -/
def point : k ⊗[A] E →ₐ[k] T :=
  Algebra.TensorProduct.lift (Algebra.ofId k T) (IsScalarTower.toAlgHom A E T)
    (fun _ _ => Commute.all _ _)

@[simp] theorem point_includeRight (x : E) :
    point A k E T (algebraMap E (k ⊗[A] E) x) = algebraMap E T x := by
  change point A k E T (1 ⊗ₜ[A] x) = _
  simp [point]

theorem point_surjective (h : Function.Surjective (algebraMap E T)) :
    Function.Surjective (point A k E T) := by
  intro t
  obtain ⟨x, rfl⟩ := h t
  exact ⟨algebraMap E (k ⊗[A] E) x, point_includeRight A k E T x⟩

/-- Kähler scalar extension followed by restriction to the target. -/
def differentialEquiv :
    letI : Algebra (k ⊗[A] E) T := (point A k E T).toAlgebra
    letI : IsScalarTower E (k ⊗[A] E) T := IsScalarTower.of_algebraMap_eq'
      (by ext x; exact (point_includeRight A k E T x).symm)
    T ⊗[E] Ω[E⁄A] ≃ₗ[T] T ⊗[k ⊗[A] E] Ω[k ⊗[A] E⁄k] := by
  letI : Algebra (k ⊗[A] E) T := (point A k E T).toAlgebra
  letI : IsScalarTower E (k ⊗[A] E) T := IsScalarTower.of_algebraMap_eq'
    (by ext x; exact (point_includeRight A k E T x).symm)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange E (k ⊗[A] E) T T Ω[E⁄A]).symm.trans
    ((KaehlerDifferential.tensorKaehlerEquiv A k E (k ⊗[A] E)).baseChange (k ⊗[A] E) T _ _)

@[simp] theorem differentialEquiv_tmul_D (t : T) (x : E) :
    letI : Algebra (k ⊗[A] E) T := (point A k E T).toAlgebra
    letI : IsScalarTower E (k ⊗[A] E) T := IsScalarTower.of_algebraMap_eq'
      (by ext x; exact (point_includeRight A k E T x).symm)
    differentialEquiv A k E T (t ⊗ₜ[E] KaehlerDifferential.D A E x) =
      t ⊗ₜ[k ⊗[A] E] KaehlerDifferential.D k (k ⊗[A] E)
        (algebraMap E (k ⊗[A] E) x) := by
  letI : Algebra (k ⊗[A] E) T := (point A k E T).toAlgebra
  letI : IsScalarTower E (k ⊗[A] E) T := IsScalarTower.of_algebraMap_eq'
    (by ext x; exact (point_includeRight A k E T x).symm)
  change (KaehlerDifferential.tensorKaehlerEquiv A k E (k ⊗[A] E)).baseChange
    (k ⊗[A] E) T _ _ (t ⊗ₜ[k ⊗[A] E] (1 ⊗ₜ[E] KaehlerDifferential.D A E x)) = _
  rw [LinearEquiv.baseChange_tmul, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]

/-- Formal smoothness of both residue algebras detects square membership.
The differential is the same ambient differential, transported by scalar change. -/
theorem reduction_mem_square [Algebra.FormallySmooth A E] [Algebra.FormallySmooth k T]
    (hs : Function.Surjective (algebraMap E T)) (x : E)
    (hx : algebraMap E T x = 0)
    (hd : (1 ⊗ₜ[E] KaehlerDifferential.D A E x : T ⊗[E] Ω[E⁄A]) = 0) :
    algebraMap E (k ⊗[A] E) x ∈ (RingHom.ker (point A k E T).toRingHom) ^ 2 := by
  letI : Algebra (k ⊗[A] E) T := (point A k E T).toAlgebra
  letI : IsScalarTower E (k ⊗[A] E) T := IsScalarTower.of_algebraMap_eq'
    (by ext y; exact (point_includeRight A k E T y).symm)
  let P := Algebra.Extension.ofSurjective (point A k E T) (point_surjective A k E T hs)
  letI : Algebra.FormallySmooth k P.Ring :=
    inferInstanceAs (Algebra.FormallySmooth k (k ⊗[A] E))
  have hm : algebraMap E (k ⊗[A] E) x ∈ P.ker := by
    change point A k E T (algebraMap E (k ⊗[A] E) x) = 0
    rw [point_includeRight, hx]
  apply (SmoothCenterPresentation.differential_zero_iff_square P ⟨_, hm⟩).mp
  change (1 : T) ⊗ₜ[k ⊗[A] E] KaehlerDifferential.D k (k ⊗[A] E)
    (algebraMap E (k ⊗[A] E) x) = 0
  exact (differentialEquiv_tmul_D A k E T 1 x).symm.trans
    ((congrArg (differentialEquiv A k E T) hd).trans
      (map_zero (differentialEquiv A k E T)))

end LocalDensityMass.SpecialFiberConormal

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
local instance ambientFiberRightAlgebra : Algebra (Ambient G a c) (k ⊗[A] Ambient G a c) :=
  Algebra.TensorProduct.rightAlgebra

local instance specialFiberCenterCommRing : CommRing (DescendedCenterRing (A := A) B k K) :=
  Ideal.Quotient.commRing _

omit [IsNoetherianRing A] in
/-- Surjective residue scalars make the contracted-center coordinates
surjective. No density of residue-rational points is used. -/
theorem coordinates_surjective (hk : Function.Surjective (algebraMap A k)) :
    Function.Surjective (coordinates B (Descended.universalPoint (A := A) B k K)) := by
  rw [Descended.universalPoint, coordinates_affineMap]
  exact (Ideal.Quotient.mk_surjective).comp (Algebra.TensorProduct.includeRight_surjective B hk)

local instance centerAwayCoordinates :
    IsLocalization.Away
      (coordinates B (Descended.universalPoint (A := A) B k K)
        (quotientMap G a (minorImage G a c))) (Localized G a c k K) := by
  change IsLocalization.Away (minor G a c k K) (Localized G a c k K)
  infer_instance

/-- The localized point is the localization of the same
surjective center coordinates. -/
theorem localizedPoint_eq :
    letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
    letI : SMul B (Localized G a c k K) := Algebra.toSMul
    letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
    localizedPoint G a c (Localized G a c k K) (minor_unit G a c k K) =
      IsLocalization.Away.mapₐ (Initial G a c) (Localized G a c k K)
        (coordinates B (Descended.universalPoint (A := A) B k K))
        (quotientMap G a (minorImage G a c)) := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : SMul B (Localized G a c k K) := Algebra.toSMul
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  apply IsLocalization.algHom_ext (Submonoid.powers (quotientMap G a (minorImage G a c)))
  ext x
  change localizedPoint G a c (Localized G a c k K) (minor_unit G a c k K) (algebraMap B (Initial G a c) x) = _
  rw [localizedPoint_apply]
  letI : IsLocalization.Away
      ((coordinates B (Descended.universalPoint (A := A) B k K)).toRingHom
        (quotientMap G a (minorImage G a c))) (Localized G a c k K) :=
    centerAwayCoordinates G a c k K
  change point G a c k K x =
    IsLocalization.Away.map (Initial G a c) (Localized G a c k K)
      (coordinates B (Descended.universalPoint (A := A) B k K)).toRingHom
      (quotientMap G a (minorImage G a c)) (algebraMap B (Initial G a c) x)
  unfold IsLocalization.Away.map
  rw [IsLocalization.map_eq]
  rfl

/-- The same ambient chart maps surjectively onto the localized center. -/
theorem ambientPoint_surjective (hk : Function.Surjective (algebraMap A k)) :
    letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
    letI : SMul B (Localized G a c k K) := Algebra.toSMul
    letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
    Function.Surjective (ambientPoint G a c (Localized G a c k K) (minor_unit G a c k K)) := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : SMul B (Localized G a c k K) := Algebra.toSMul
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  unfold ambientPoint
  rw [localizedPoint_eq]
  exact (IsLocalization.Away.mapₐ_surjective_of_surjective
    (Aₚ := Initial G a c) (Bₚ := Localized G a c k K)
    (quotientMap G a (minorImage G a c)) (coordinates_surjective k K hk)).comp
      (comparison_surjective G a c)

/-- The residue ambient surjection onto the same localized center. -/
def specialFiberPoint : k ⊗[A] Ambient G a c →ₐ[k] Localized G a c k K := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : SMul B (Localized G a c k K) := Algebra.toSMul
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) (Localized G a c k K) :=
    (ambientPoint G a c (Localized G a c k K) (minor_unit G a c k K)).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Localized G a c k K) := IsScalarTower.of_algHom _
  exact SpecialFiberConormal.point A k (Ambient G a c) (Localized G a c k K)

/-- The special-fiber point is surjective, derived from coordinates. -/
theorem specialFiberPoint_surjective (hk : Function.Surjective (algebraMap A k)) :
    Function.Surjective (specialFiberPoint G a c k K) := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : SMul B (Localized G a c k K) := Algebra.toSMul
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) (Localized G a c k K) :=
    (ambientPoint G a c (Localized G a c k K) (minor_unit G a c k K)).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Localized G a c k K) := IsScalarTower.of_algHom _
  exact SpecialFiberConormal.point_surjective A k (Ambient G a c) (Localized G a c k K)
    (ambientPoint_surjective G a c k K hk)

omit [CategoryTheory.GrpObj (affine (A := A) B)] in
/-- Base change derives smoothness of the residue ambient chart. -/
theorem specialFiber_smooth : Algebra.Smooth k (k ⊗[A] Ambient G a c) := by
  letI := ambient_smooth G a c
  infer_instance

variable [Algebra.FiniteType A B] [Fintype k] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

/-- Localization derives smoothness of the same contracted-center target. -/
theorem localizedCenter_smooth : Algebra.Smooth k (Localized G a c k K) := by
  letI := Descended.CenterGroup.algebra_smooth (A := A) B k K
  letI : Algebra.Smooth (DescendedCenterRing (A := A) B k K) (Localized G a c k K) :=
    Algebra.Smooth.of_isLocalization_Away (minor G a c k K)
  exact Algebra.Smooth.comp k (DescendedCenterRing (A := A) B k K) (Localized G a c k K)

/-- Every chart-to-group kernel equation reduces into the square of the
residue-center ideal, using the verified restricted differential map. -/
theorem kernel_reduction_mem_square (hk : Function.Surjective (algebraMap A k))
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : Ambient G a c) (hx : comparison G a c x = 0) :
    algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) x ∈
      (RingHom.ker (specialFiberPoint G a c k K).toRingHom) ^ 2 := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : SMul B (Localized G a c k K) := Algebra.toSMul
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) (Localized G a c k K) :=
    (ambientPoint G a c (Localized G a c k K) (minor_unit G a c k K)).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Localized G a c k K) := IsScalarTower.of_algHom _
  letI := ambient_smooth G a c
  letI := localizedCenter_smooth G a c k K
  apply SpecialFiberConormal.reduction_mem_square A k (Ambient G a c) (Localized G a c k K)
    (ambientPoint_surjective G a c k K hk) x
  · change localizedPoint G a c (Localized G a c k K) (minor_unit G a c k K) (comparison G a c x) = 0
    rw [hx, map_zero]
  · exact d_kernel_zero G a c k K hr x hx

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
attribute [local instance] Algebra.TensorProduct.rightAlgebra
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage derives the smooth residue chart and open center,
its surjection, and square membership for all reduced kernel equations. -/
theorem geometricDilatationStage_identityJacobian_residueSquares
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
      Algebra.Smooth κ (κ ⊗[A] Ambient G a c) ∧
      Algebra.Smooth κ (Center.Localized G a c κ (AlgebraicClosure κ)) ∧
      Function.Surjective (Center.specialFiberPoint G a c κ (AlgebraicClosure κ)) ∧
      (∀ x : Ambient G a c, comparison G a c x = 0 →
        algebraMap (Ambient G a c) (κ ⊗[A] Ambient G a c) x ∈
          (RingHom.ker (Center.specialFiberPoint G a c κ (AlgebraicClosure κ)).toRingHom) ^ 2) := by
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
  have hk : Function.Surjective (algebraMap A κ) := D.reduction_surjective
  exact ⟨r, a, c, hu, Center.specialFiber_smooth G a c κ,
    Center.localizedCenter_smooth G a c κ (AlgebraicClosure κ),
    Center.specialFiberPoint_surjective G a c κ (AlgebraicClosure κ) hk,
    fun x hx => Center.kernel_reduction_mem_square G a c κ (AlgebraicClosure κ) hk hr x hx⟩
end LocalDensityMass.BasedLattice
