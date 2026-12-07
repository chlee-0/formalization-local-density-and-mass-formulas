import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelFinitePoints
import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldPointAuxiliarySupport
import LocalDensityMass.Foundations.FiniteGroups.PrimeOrderRoot

/-! Same U points and prime-order roots share ONE finite field. All
coordinates and exact source-point orders are retained. No integral
order-preserving lift or odd-prime exclusion is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance primeFieldSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance primeFieldReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance primeFieldReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance primeFieldReducedFiniteType :
    LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- The true U-to-inclusion reflects all scheme points. -/
theorem residualReducedKernelSourcePointHom_injective
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Injective (L.residualReducedKernelSourcePointHom D m hm X) := by
  letI := L.residualReducedKernelSourceInclusion_closed D m hm
  letI : Mono (L.residualReducedKernelSourceInclusion D m hm).left := inferInstance
  letI : Mono (L.residualReducedKernelSourceInclusion D m hm) := Over.mono_of_mono_left _
  intro p q h
  exact (cancel_mono (L.residualReducedKernelSourceInclusion D m hm)).mp h

/-- Exact order is preserved by the inclusion on all tests. -/
theorem residualReducedKernelSourcePoint_orderOf
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm) :
    orderOf (p ≫ L.residualReducedKernelSourceInclusion D m hm) = orderOf p :=
  orderOf_injective (L.residualReducedKernelSourcePointHom D m hm X)
    (L.residualReducedKernelSourcePointHom_injective D m hm X) p

/-- A same geometric U point and a constructed primitive l-th root live over
ONE finite field. Exact point/source orders, old scalar precomposition
and every old Gamma coordinate are preserved. No root/field certificate is input. -/
theorem residualReducedKernelPoint_prime_root_field
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) :
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra κ E,
      letI := hE
      letI := hF
      letI := hA
      ∃ j : E →ₐ[κ] K, Function.Injective j ∧
        ∃ q : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm,
          ∃ z : E, orderOf z = l ∧
            AffineEtaleReduction.affineMap j ≫ q = p ∧
            orderOf q = orderOf p ∧
            orderOf (q ≫ L.residualReducedKernelSourceInclusion D m hm) = orderOf p ∧
            orderOf (j z) = l ∧
            ∀ r : NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm),
              j (AffineEtaleReduction.coordinates _ (q ≫
                (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r) =
                  AffineEtaleReduction.coordinates _ (p ≫
                    (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  obtain ⟨w,hw⟩ := PrimeOrderRoot.exists_odd_prime_order K l hl hne
  obtain ⟨E,hE,hF,hA,hs⟩ := AffineFiniteFieldPoints.factor_with_element
    (L.residualReducedKernelObject D m hm) p w
  letI := hE
  letI := hF
  letI := hA
  obtain ⟨j,hj,q,z,hq,hz,hc⟩ := hs
  have ho : orderOf q = orderOf p := by
    rw [← hq]
    exact (AffineFiniteFieldPoints.precompose_orderOf _ j hj q).symm
  have hr : orderOf (j z) = l := hz ▸ hw
  have he : orderOf z = l := (orderOf_injective j.toMonoidHom hj z).symm.trans hr
  refine ⟨E,hE,hF,hA,j,hj,q,z,he,hq,ho,?_,hr,hc⟩
  exact (L.residualReducedKernelSourcePoint_orderOf D m hm _ q).trans ho
end LocalDensityMass.BasedLattice
