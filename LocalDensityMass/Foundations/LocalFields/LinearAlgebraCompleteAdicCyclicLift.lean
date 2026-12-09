import LocalDensityMass.Foundations.LocalFields.CompleteAdicCyclicLift
import LocalDensityMass.Foundations.LocalFields.AdicCyclicStep
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelIntegralRoot

/-! Complete exact-order points of the terminal integral group.
The receiving local finite etale algebra and entire residue map are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance completeCyclicSourceGroup :
    GrpObj (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
local instance completeCyclicResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance completeCyclicReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance completeCyclicReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- Both scalar projections give the residue-to-integral-model
point MulEquiv on every residue algebra. This is not a naive-matrix comparison. -/
def residueIntegralModelPoints (E : Type u) [CommRing E] [Algebra κ E] :
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    (AffineEtaleReduction.affine (A := κ) E ⟶ L.componentResidueObject D m) ≃*
      (AffineEtaleReduction.affine (A := A) E ⟶
        AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  let d := Spec.map (CommRingCat.ofHom D.reduction)
  letI : GrpObj (L.componentResiduePullback D m) :=
    Functor.grpObjObj (F := Over.pullback d)
  let G := AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier
  let X := AffineEtaleReduction.affine (A := κ) E
  have hs : (AffineEtaleReduction.affine (A := A) E).hom = X.hom ≫ d :=
    Spec.map_comp (CommRingCat.ofHom D.reduction) (CommRingCat.ofHom (algebraMap κ E))
  let eX := ScalarFiber.testMapIso _ _ hs
  letI : IsMonHom (L.componentResidueGroupIso D m).hom :=
    CategoryTheory.isMonHom_ofIso (L.componentResidueGroupIso D m)
  letI : IsMonHom (L.componentResidueGroupIso D m).symm.hom :=
    show IsMonHom (L.componentResidueGroupIso D m).inv from inferInstance
  exact ((ScalarFiber.postIsoPoints (L.componentResidueGroupIso D m).symm X).trans
    (ScalarFiber.testPointsMulEquiv d G X)).trans (ScalarFiber.preIsoPoints G eX)

/-- The same U point, inclusion, and scalar-reduction square start the complete
integral group lift. Receiving realization data are the prior O/rho formulation. -/
def reducedKernelIntegralModelPoint (E : Type u) [CommRing E] [Algebra κ E]
    (q : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm) :
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    AffineEtaleReduction.affine (A := A) E ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier :=
  L.residueIntegralModelPoints D m E (q ≫ L.residualReducedKernelSourceInclusion D m hm)

theorem reducedKernelIntegralModelPoint_order (E : Type u) [CommRing E] [Algebra κ E]
    (q : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm) :
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    orderOf (L.reducedKernelIntegralModelPoint D m hm E q) = orderOf q := by
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  exact ((L.residueIntegralModelPoints D m E).orderOf_eq _).trans
    (L.residualReducedKernelSourcePoint_orderOf D m hm _ q)

include hm
/-- The group has a complete exact-order lift over the same O and rho.
Smoothness/completeness/2-in-maximal are derived, not supplied lift certificates. -/
theorem complete_prime_order_lift
    (O : Type u) [CommRing O] [Algebra A O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]
    {E : Type u} [CommRing E] [Algebra A E]
    (ρ : O →ₐ[A] E) (hρ : Function.Surjective ρ)
    (hker : RingHom.ker ρ.toRingHom = maximalIdeal O)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)
    (x : AffineEtaleReduction.affine (A := A) E ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hx : orderOf x = l) :
    ∃ g : AffineEtaleReduction.affine (A := A) O ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier,
      AffineEtaleReduction.pointsMap (L.geometricDilatationStage D m).carrier ρ g = x ∧
        g ^ l = 1 ∧ orderOf g = l := by
  let R := (L.geometricDilatationStage D m).carrier
  letI : Algebra.Smooth A R := L.geometricDilatationStage_smooth_of_initial_le D m hm
  letI : IsAdicComplete (maximalIdeal O) O := SmoothEtalePointLifting.maximalIdeal_complete (A := A)
  letI : IsAdicComplete (RingHom.ker ρ.toRingHom) O := hker ▸ inferInstance
  have ht : (2 : O) ∈ RingHom.ker ρ.toRingHom := by
    rw [hker]
    exact localEtale_two_mem_maximalIdeal D O
  exact CompleteAdicCyclicLift.exists_prime_order_lift_of_surjective R ρ hρ ht l hl hne x hx

/-- Complete order-preserving lift of the reduced phi-kernel point,
retaining its inclusion and entire model reduction. -/
theorem reducedKernel_complete_prime_order_lift
    (E : Type u) [CommRing E] [Algebra κ E]
    (q : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) (hq : orderOf q = l) :
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    ∀ (O : Type u) [CommRing O] [Algebra A O] [IsLocalRing O]
      [Module.Finite A O] [Algebra.Etale A O]
      (ρ : O →ₐ[A] E), Function.Surjective ρ →
        RingHom.ker ρ.toRingHom = maximalIdeal O →
        ∃ g : AffineEtaleReduction.affine (A := A) O ⟶
          AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier,
          AffineEtaleReduction.pointsMap (L.geometricDilatationStage D m).carrier ρ g =
            L.reducedKernelIntegralModelPoint D m hm E q ∧ g ^ l = 1 ∧ orderOf g = l := by
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  intro O _ _ _ _ _ ρ hρ hker
  exact L.complete_prime_order_lift D m hm O ρ hρ hker l hl hne _
    ((L.reducedKernelIntegralModelPoint_order D m hm E q).trans hq)

/-- Same geometric U point and root field/DVR/scalar root now retain a
complete exact-order group point, with all previous witnesses. -/
theorem residualReducedKernelPoint_complete_root_field
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) (hx : orderOf x = l) :
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra κ E,
      letI := hE
      letI := hF
      letI := hA
      letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
      ∃ j : E →ₐ[κ] K, Function.Injective j ∧
        ∃ q : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm,
          ∃ z : E, orderOf z = l ∧
            AffineEtaleReduction.affineMap j ≫ q = x ∧
            orderOf q = orderOf x ∧
            orderOf (q ≫ L.residualReducedKernelSourceInclusion D m hm) = orderOf x ∧
            orderOf (j z) = l ∧
            (∀ r : NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm),
              j (AffineEtaleReduction.coordinates _ (q ≫
                (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r) =
                  AffineEtaleReduction.coordinates _ (x ≫
                    (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r) ∧
            ∃ p : Polynomial A, p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧
              Algebra.Etale A (AdjoinRoot p) ∧
              ∃ hr : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
                letI := hr
                letI := hd
                IsDiscreteValuationRing (AdjoinRoot p) ∧
                  IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) ∧
                  ∃ ρ : AdjoinRoot p →ₐ[A] E, Function.Surjective ρ ∧
                    RingHom.ker ρ.toRingHom = maximalIdeal (AdjoinRoot p) ∧
                    (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) = maximalIdeal (AdjoinRoot p) ∧
                    Ideal.ramificationIdx'
                      (maximalIdeal A) (maximalIdeal (AdjoinRoot p)) = 1 ∧
                    IsUnit (l : AdjoinRoot p) ∧
                    (∃! a : AdjoinRoot p, a ^ l = 1 ∧ ρ a = z ∧ orderOf a = l ∧ IsUnit a ∧
                      ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ))) ∧
                      ∃ g : AffineEtaleReduction.affine (A := A) (AdjoinRoot p) ⟶
                        AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier,
                        AffineEtaleReduction.pointsMap (L.geometricDilatationStage D m).carrier ρ g =
                          L.reducedKernelIntegralModelPoint D m hm E q ∧ g ^ l = 1 ∧ orderOf g = l := by
  obtain ⟨E,hE,hF,hA,hs⟩ := L.residualReducedKernelPoint_integral_root_field D m hm K x l hl hne
  letI := hE
  letI := hF
  letI := hA
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hs⟩ := hs
  letI := hf
  letI := he
  letI := hr
  letI := hd
  obtain ⟨hv,hcomplete,ρ,hρ,hker,hmax,hram,hunit,hroot⟩ := hs
  obtain ⟨g,hg,hpow,horder⟩ := L.reducedKernel_complete_prime_order_lift D m hm E q l hl hne
    (ho.trans hx) (AdjoinRoot p) ρ hρ hker
  exact ⟨E,hE,hF,hA,j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hv,hcomplete,
    ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder⟩
end LocalDensityMass.BasedLattice
