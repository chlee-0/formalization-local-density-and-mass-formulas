import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IntegralMuScheme
import LocalDensityMass.Foundations.FiniteGroups.LinearAlgebraIntegralCyclicScheme

/-! The polynomial mu_l morphism for the same U point. -/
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
local instance integralMuSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
variable (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance integralMuResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance integralMuReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance integralMuReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- Geometric point, field, complete DVR, primitive root and full
integral isometry construct the polynomial mu_l group morphism. -/
theorem residualReducedKernelPoint_integral_mu_scheme_field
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
                            IsMonHom (L.integralCyclicGroupMorphism D m (AdjoinRoot p) l g hg) ∧
                            ∃ a : AdjoinRoot p, ∃ ha : a ^ l = 1, ρ a = z ∧ orderOf a = l ∧ IsUnit a ∧
                              ∃ hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)),
                                letI := PolynomialCyclicSplit.schemeGroup l a ha hu
                                IsMonHom (IntegralMuScheme.morphism
                                  (L.geometricDilatationStage D m).carrier (AdjoinRoot p) l a ha hu g hg) ∧
                                (IntegralCyclicScheme.points (A := A)
                                  (L.geometricDilatationStage D m).carrier (AdjoinRoot p) (AdjoinRoot p))
                                  (IntegralMuScheme.labelledPoint (AdjoinRoot p) l a ha hu
                                    (Multiplicative.ofAdd (1 : ZMod l)) ≫
                                    IntegralMuScheme.morphism (L.geometricDilatationStage D m).carrier
                                      (AdjoinRoot p) l a ha hu g hg) = g ∧
                                AffineEtaleReduction.coordinates
                                  (PolynomialCyclicSplit.coordinate (O := AdjoinRoot p) l)
                                  (IntegralMuScheme.labelledPoint (AdjoinRoot p) l a ha hu
                                    (Multiplicative.ofAdd (1 : ZMod l)))
                                  (AdjoinRoot.root (PolynomialCyclicSplit.polynomial (O := AdjoinRoot p) l)) = a := by
  letI : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨E,hE,hF,hA,hs⟩ := L.residualReducedKernelPoint_integral_cyclic_scheme_field D m hm K x l hl hne hx
  letI := hE
  letI := hF
  letI := hA
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hs⟩ := hs
  letI := hf
  letI := he
  letI := hr
  letI := hd
  obtain ⟨hv,hcomplete,ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder,haord,hapow,hcyclic⟩ := hs
  have hroot' := hroot
  obtain ⟨a,⟨ha,hred,haorder,hau,hu⟩,_⟩ := hroot
  refine ⟨E,hE,hF,hA,j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hv,hcomplete,
    ρ,hρ,hker,hmax,hram,hunit,hroot',g,hg,hpow,horder,haord,hapow,hcyclic,
    a,ha,hred,haorder,hau,hu,?_,?_,?_⟩
  · exact IntegralMuScheme.morphism_isMonHom _ _ l a ha hu g horder
  · exact IntegralMuScheme.morphism_generator _ _ l a ha hu g horder
  · exact IntegralMuScheme.labelledPoint_generator_root _ l a ha hu

end LocalDensityMass.BasedLattice
