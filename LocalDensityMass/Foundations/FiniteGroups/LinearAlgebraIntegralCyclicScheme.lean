import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme
import LocalDensityMass.Foundations.OrthogonalGroups.CyclicIsometryCoordinates

/-! The integral cyclic scheme map for the same U point. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory IsLocalRing Polynomial
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance integralCyclicSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
variable (O : Type u) [CommRing O] [Algebra A O]
  (l : ℕ) [NeZero l]
  (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
  (hg : orderOf g = l)

/-- Same integral point gives a cyclic morphism to the O-pullback. -/
def integralCyclicGroupMorphism : IntegralCyclicScheme.constant O l ⟶
    IntegralCyclicScheme.target (A := A) (L.geometricDilatationStage D m).carrier O :=
  IntegralCyclicScheme.morphism _ O l g hg

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem integralCyclicGroupMorphism_isMonHom :
    letI := IntegralCyclicScheme.constantGroup O l
    letI := IntegralCyclicScheme.targetGroup (A := A) (L.geometricDilatationStage D m).carrier O
    IsMonHom (L.integralCyclicGroupMorphism D m O l g hg) :=
  IntegralCyclicScheme.morphism_isMonHom _ O l g hg

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- All coefficients, including both arrays, pass through the true first projection. -/
theorem integralCyclicGroupMorphism_fst :
    (L.integralCyclicGroupMorphism D m O l g hg).left ≫
      pullback.fst (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (IntegralCyclicScheme.scalarMap (A := A) O) =
          (IntegralCyclicScheme.familyMap (L.geometricDilatationStage D m).carrier O l g hg).left :=
  IntegralCyclicScheme.morphism_fst _ O l g hg

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The old complete integral g is the O-generator value, without action certificates. -/
theorem integralCyclicGroupMorphism_generator :
    (IntegralCyclicScheme.points (A := A) (L.geometricDilatationStage D m).carrier O O)
      (IntegralCyclicScheme.evaluation O l (Multiplicative.ofAdd (1 : ZMod l)) ≫
        L.integralCyclicGroupMorphism D m O l g hg) = g :=
  IntegralCyclicScheme.morphism_generator _ O l g hg

variable (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance integralCyclicResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance integralCyclicReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance integralCyclicReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- Geometric point, field, complete DVR, primitive root and full
integral isometry now construct the O-base cyclic group morphism. -/
theorem residualReducedKernelPoint_integral_cyclic_scheme_field
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) (hx : orderOf x = l) :
    letI : NeZero l := ⟨hl.ne_zero⟩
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
            ∃ p : Polynomial A, p.Monic ∧ ∃ hf : Module.Finite A (AdjoinRoot p),
              ∃ he : Algebra.Etale A (AdjoinRoot p), letI := hf; letI := he;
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
                          L.reducedKernelIntegralModelPoint D m hm E q ∧ g ^ l = 1 ∧ ∃ hg : orderOf g = l,
                            orderOf (L.smoothTensorPoints D m (AdjoinRoot p) g) = l ∧
                            (L.smoothTensorPoints D m (AdjoinRoot p) g) ^ l = 1 ∧
                            letI := IntegralCyclicScheme.constantGroup (AdjoinRoot p) l
                            letI := IntegralCyclicScheme.targetGroup (A := A)
                              (L.geometricDilatationStage D m).carrier (AdjoinRoot p)
                            IsMonHom (L.integralCyclicGroupMorphism D m (AdjoinRoot p) l g hg) := by
  letI : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨E,hE,hF,hA,hs⟩ := L.residualReducedKernelPoint_complete_isometry_field D m hm K x l hl hne hx
  letI := hE
  letI := hF
  letI := hA
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hs⟩ := hs
  letI := hf
  letI := he
  letI := hr
  letI := hd
  obtain ⟨hv,hcomplete,ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder,haord,hapow⟩ := hs
  exact ⟨E,hE,hF,hA,j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hv,hcomplete,
    ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder,haord,hapow,
      L.integralCyclicGroupMorphism_isMonHom D m (AdjoinRoot p) l g horder⟩

end LocalDensityMass.BasedLattice
