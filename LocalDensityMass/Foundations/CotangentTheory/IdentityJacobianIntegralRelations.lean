import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianSpecialFiber

/-! Scalar-reduction kernels and integral square pullback for the same
smooth ambient chart. The kernel equations lie in (π)E + J_E². Density on the
open lift family and the stronger J_E² containment are separate obligations. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ScalarReductionKernel
universe u
variable (A k E : Type u) [CommRing A] [CommRing k] [CommRing E]
  [Algebra A k] [Algebra A E]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Tensor right exactness computes the literal scalar-reduction kernel.
No flatness, domain or smoothness of the target algebra is needed. -/
theorem kernel_eq_map (hk : Function.Surjective (algebraMap A k)) :
    RingHom.ker (algebraMap E (k ⊗[A] E)) =
      (RingHom.ker (algebraMap A k)).map (algebraMap A E) := by
  let f := Algebra.ofId A k
  let e := Algebra.TensorProduct.lid A E
  let q := Algebra.TensorProduct.map f (AlgHom.id A E)
  have hq : q = (Algebra.TensorProduct.includeRight : E →ₐ[A] k ⊗[A] E).comp e.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a x
    change (algebraMap A k a) ⊗ₜ[A] x = 1 ⊗ₜ[A] (a • x)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (TensorProduct.tmul_smul a (1 : k) x).symm
  have h := Algebra.TensorProduct.rTensor_ker (R := A) (S := A) (C := E) f hk
  have hm := congrArg (fun I : Ideal (A ⊗[A] E) => I.map e.toAlgHom.toRingHom) h
  change (RingHom.ker q.toRingHom).map e.toAlgHom.toRingHom = _ at hm
  rw [hq] at hm
  change (RingHom.ker ((Algebra.TensorProduct.includeRight : E →ₐ[A] k ⊗[A] E).toRingHom.comp
    e.toAlgHom.toRingHom)).map e.toAlgHom.toRingHom = _ at hm
  rw [← RingHom.comap_ker,
    Ideal.map_comap_of_surjective e.toAlgHom.toRingHom e.surjective] at hm
  change RingHom.ker (Algebra.TensorProduct.includeRight : E →ₐ[A] k ⊗[A] E).toRingHom =
    ((RingHom.ker f.toRingHom).map
      (Algebra.TensorProduct.includeLeft : A →ₐ[A] A ⊗[A] E).toRingHom).map e.toAlgHom.toRingHom at hm
  rw [Ideal.map_map] at hm
  have hc : e.toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[A] A ⊗[A] E).toRingHom = algebraMap A E := by
    ext a
    change a • (1 : E) = algebraMap A E a
    rw [Algebra.smul_def, mul_one]
  rw [hc] at hm
  exact hm

/-- A principal scalar kernel extends to the same principal ideal in E. -/
theorem kernel_eq_span (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π}) :
    RingHom.ker (algebraMap E (k ⊗[A] E)) = Ideal.span {algebraMap A E π} := by
  rw [kernel_eq_map A k E hk, hker, Ideal.map_span, Set.image_singleton]

end LocalDensityMass.ScalarReductionKernel

namespace LocalDensityMass.SurjectiveSquarePullback
universe u
variable {E S : Type u} [CommRing E] [CommRing S]

/-- The exact pullback of an ideal square under a surjection. -/
theorem comap_square (q : E →+* S) (hq : Function.Surjective q) (J : Ideal S) :
    (J ^ 2).comap q = (J.comap q) ^ 2 ⊔ RingHom.ker q := by
  have hm : ((J.comap q) ^ 2).map q = J ^ 2 := by
    rw [Ideal.map_pow, Ideal.map_comap_of_surjective q hq]
  rw [← hm, Ideal.comap_map_of_surjective q hq, ← RingHom.ker_eq_comap_bot]

end LocalDensityMass.SurjectiveSquarePullback

namespace LocalDensityMass.SpecialFiberConormal
universe u
variable (A k E T : Type u) [CommRing A] [CommRing k] [CommRing E] [CommRing T]
variable [Algebra A k] [Algebra A E] [Algebra A T] [Algebra k T]
  [IsScalarTower A k T] [Algebra E T] [IsScalarTower A E T]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The same integral center ideal is the pullback of the residue ideal. -/
theorem centerKernel_comap :
    (RingHom.ker (point A k E T).toRingHom).comap (algebraMap E (k ⊗[A] E)) =
      RingHom.ker (algebraMap E T) := by
  ext x
  change point A k E T (algebraMap E (k ⊗[A] E) x) = 0 ↔ algebraMap E T x = 0
  rw [point_includeRight]

/-- Reduced square membership pulls back to (π)E plus the same integral center square. -/
theorem reduction_square_iff (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π}) (x : E) :
    algebraMap E (k ⊗[A] E) x ∈ (RingHom.ker (point A k E T).toRingHom) ^ 2 ↔
      x ∈ Ideal.span {algebraMap A E π} ⊔ (RingHom.ker (algebraMap E T)) ^ 2 := by
  change x ∈ ((RingHom.ker (point A k E T).toRingHom) ^ 2).comap
    (algebraMap E (k ⊗[A] E)) ↔ _
  rw [SurjectiveSquarePullback.comap_square (algebraMap E (k ⊗[A] E))
    (Algebra.TensorProduct.includeRight_surjective E hk),
    centerKernel_comap, ScalarReductionKernel.kernel_eq_span A k E hk π hker, sup_comm]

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
@[reducible] def integralQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def integralAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
local instance integralFiberRightAlgebra : Algebra (Ambient G a c) (k ⊗[A] Ambient G a c) :=
  Algebra.TensorProduct.rightAlgebra
local instance integralCenterCommRing : CommRing (DescendedCenterRing (A := A) B k K) :=
  Ideal.Quotient.commRing _

/-- The ambient coordinate map to the same localized contracted center. -/
def ambientCoordinates : Ambient G a c →ₐ[A] Localized G a c k K := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  exact ambientPoint G a c (Localized G a c k K) (minor_unit G a c k K)

/-- The integral ideal of that open center in the ambient chart. -/
def integralIdeal : Ideal (Ambient G a c) := RingHom.ker (ambientCoordinates G a c k K).toRingHom

/-- The special-fiber point recovers the same ambient coordinates. -/
@[simp] theorem specialFiberPoint_includeRight (x : Ambient G a c) :
    specialFiberPoint G a c k K (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) x) =
      ambientCoordinates G a c k K x := by
  letI : Algebra B (Localized G a c k K) := (point G a c k K).toAlgebra
  letI : IsScalarTower A B (Localized G a c k K) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) (Localized G a c k K) :=
    (ambientPoint G a c (Localized G a c k K) (minor_unit G a c k K)).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Localized G a c k K) := IsScalarTower.of_algHom _
  exact SpecialFiberConormal.point_includeRight A k (Ambient G a c) (Localized G a c k K) x

/-- The same integral center ideal is the residue ideal's preimage. -/
theorem integralIdeal_eq_comap : integralIdeal G a c k K =
    (RingHom.ker (specialFiberPoint G a c k K).toRingHom).comap
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c)) := by
  ext x
  change ambientCoordinates G a c k K x = 0 ↔ specialFiberPoint G a c k K
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) x) = 0
  rw [specialFiberPoint_includeRight]

omit [CategoryTheory.GrpObj (affine (A := A) B)] in
/-- The scalar reduction has kernel (π) in the same ambient chart. -/
theorem ambientReduction_kernel (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π}) :
    RingHom.ker (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c)) =
      Ideal.span {algebraMap A (Ambient G a c) π} :=
  ScalarReductionKernel.kernel_eq_span A k (Ambient G a c) hk π hker

/-- The exact square pullback along the literal ambient scalar reduction. -/
theorem residueSquare_comap (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π}) :
    ((RingHom.ker (specialFiberPoint G a c k K).toRingHom) ^ 2).comap
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c)) =
        Ideal.span {algebraMap A (Ambient G a c) π} ⊔ integralIdeal G a c k K ^ 2 := by
  rw [SurjectiveSquarePullback.comap_square
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c))
    (Algebra.TensorProduct.includeRight_surjective (Ambient G a c) hk),
    ← integralIdeal_eq_comap, ambientReduction_kernel G a c k hk π hker, sup_comm]

variable [Algebra.FiniteType A B] [Fintype k] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

/-- All chart-to-group kernel equations lie in (π)E plus the same
integral center square. No density on open lift points is assumed or asserted. -/
theorem kernel_mem_pi_add_square (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : Ambient G a c) (hx : comparison G a c x = 0) :
    x ∈ Ideal.span {algebraMap A (Ambient G a c) π} ⊔ integralIdeal G a c k K ^ 2 := by
  rw [← residueSquare_comap G a c k K hk π hker]
  exact kernel_reduction_mem_square G a c k K hk hr x hx

/-- The relation decomposes as πg+h with h in the same center square.
Membership of g in the center ideal still requires open-lift density. -/
theorem kernel_exists_pi_add_square (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : Ambient G a c) (hx : comparison G a c x = 0) :
    ∃ g h : Ambient G a c, h ∈ integralIdeal G a c k K ^ 2 ∧
      x = algebraMap A (Ambient G a c) π * g + h := by
  obtain ⟨z, hz, h, hh, he⟩ := Submodule.mem_sup.mp
    (kernel_mem_pi_add_square G a c k K hk π hker hr x hx)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hz
  exact ⟨g, h, hh, by simpa only [hg] using he.symm⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each same stage derives scalar-reduction kernel (π)E and
all integral kernel relations in (π)E+J_E², with πg+h decompositions. -/
theorem geometricDilatationStage_identityJacobian_integralRelations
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
      RingHom.ker (algebraMap (Ambient G a c) (κ ⊗[A] Ambient G a c)) =
        Ideal.span {algebraMap A (Ambient G a c) D.uniformizer} ∧
      (∀ x : Ambient G a c, comparison G a c x = 0 →
        x ∈ Ideal.span {algebraMap A (Ambient G a c) D.uniformizer} ⊔
          Center.integralIdeal G a c κ (AlgebraicClosure κ) ^ 2 ∧
        ∃ g h : Ambient G a c, h ∈ Center.integralIdeal G a c κ (AlgebraicClosure κ) ^ 2 ∧
          x = algebraMap A (Ambient G a c) D.uniformizer * g + h) := by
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
  have hker : RingHom.ker (algebraMap A κ) = Ideal.span {D.uniformizer} := D.reduction_kernel
  exact ⟨r, a, c, hu, ambient_smooth G a c,
    Center.ambientReduction_kernel G a c κ hk D.uniformizer hker,
    fun x hx => ⟨Center.kernel_mem_pi_add_square G a c κ (AlgebraicClosure κ) hk
      D.uniformizer hker hr x hx, Center.kernel_exists_pi_add_square G a c κ (AlgebraicClosure κ)
      hk D.uniformizer hker hr x hx⟩⟩
end LocalDensityMass.BasedLattice
