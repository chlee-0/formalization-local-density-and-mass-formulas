import LocalDensityMass.Foundations.FiniteGroups.CyclicPointCoordinates
import LocalDensityMass.Foundations.LocalFields.LinearAlgebraCompleteAdicCyclicLift

/-! Faithful h actions and full cyclic coordinate families.
The inverse comparison uses only smooth integral receiving algebras;
no faithful naive-matrix test on a nonflat residue algebra is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance cyclicIsometrySourceGroup : GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
variable (O : Type u) [CommRing O] [Algebra A O] [Algebra.Smooth A O]

/-- The h inverse-matrix point equivalence over smooth O. -/
def smoothMatrixPoints :
    (affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) ≃*
      NaiveOrthogonal.Point L.gram O := by
  letI : Smooth (affine (A := A) O).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  exact (L.geometricDilatationSource_smoothPointsMulEquiv D m (affine (A := A) O)).trans
    (NaiveOrthogonal.affinePointsMulEquiv L.gram O)

/-- Entire naive coordinate map is the old comparison. -/
theorem smoothMatrixPoints_coordinates
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    NaiveOrthogonal.lift L.gram (L.smoothMatrixPoints D m O g) =
      (coordinates (L.geometricDilatationStage D m).carrier g).comp
        (L.geometricDilatationSourceCoordinateMap D m) := by
  apply (NaiveOrthogonal.represented L.gram).injective
  rw [NaiveOrthogonal.represented_lift]
  letI : Smooth (affine (A := A) O).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  change NaiveOrthogonal.affinePointsMulEquiv L.gram O
    (g ≫ affineMap (L.geometricDilatationSourceCoordinateMap D m)) = _
  have hg := congrArg
    (fun p : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier =>
      p ≫ affineMap (L.geometricDilatationSourceCoordinateMap D m))
    (affineMap_coordinates (L.geometricDilatationStage D m).carrier g)
  have hmap : g ≫ affineMap (L.geometricDilatationSourceCoordinateMap D m) =
      affineMap ((coordinates (L.geometricDilatationStage D m).carrier g).comp
        (L.geometricDilatationSourceCoordinateMap D m)) :=
    hg.symm.trans (affineMap_comp (L.geometricDilatationSourceCoordinateMap D m)
      (coordinates (L.geometricDilatationStage D m).carrier g)).symm
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv L.gram O) hmap).trans
    (NaiveOrthogonal.affinePointsMulEquiv_affinePoint L.gram
      ((coordinates (L.geometricDilatationStage D m).carrier g).comp
        (L.geometricDilatationSourceCoordinateMap D m)))

/-- Same h tensor isometry group, including zero rank. -/
def smoothTensorPoints :
    (affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) ≃*
      L.tensorOrthogonalGroup (T := O) :=
  (L.smoothMatrixPoints D m O).trans (L.naiveOrthogonalPointsMulEquiv (T := O))

theorem smoothTensorPoints_order
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    orderOf (L.smoothTensorPoints D m O g) = orderOf g :=
  (L.smoothTensorPoints D m O).orderOf_eq g

/-- All vector values are the matrix action on the old tensor basis. -/
theorem smoothTensorPoints_action
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    (L.smoothTensorPoints D m O g).val =
      NaiveOrthogonal.linearEquiv L.gram (L.tensorBasis (T := O))
        (L.smoothMatrixPoints D m O g) :=
  NaiveOrthogonal.isometriesEquiv_val L.gram (L.tensorBasis (T := O))
    (L.tensorPairing (T := O)) L.tensorPairing_matrix _

/-- Arbitrary receiving scalar reduction retains both matrices and entire
coordinate comparison; target E need not be smooth, flat, reduced or a field. -/
theorem smoothMatrixPoints_reduction
    {E : Type u} [CommRing E] [Algebra A E] (ρ : O →ₐ[A] E)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    NaiveOrthogonal.Point.mapHom L.gram ρ (L.smoothMatrixPoints D m O g) =
      NaiveOrthogonal.represented L.gram
        ((coordinates (L.geometricDilatationStage D m).carrier
          (pointsMap (L.geometricDilatationStage D m).carrier ρ g)).comp
            (L.geometricDilatationSourceCoordinateMap D m)) := by
  have hp := L.smoothMatrixPoints_coordinates D m O g
  have hn := NaiveOrthogonal.represented_natural L.gram ρ
    (NaiveOrthogonal.lift L.gram (L.smoothMatrixPoints D m O g))
  rw [NaiveOrthogonal.represented_lift,hp,← AlgHom.comp_assoc] at hn
  change NaiveOrthogonal.Point.map L.gram ρ (L.smoothMatrixPoints D m O g) =
    NaiveOrthogonal.represented L.gram
      ((coordinates (L.geometricDilatationStage D m).carrier (affineMap ρ ≫ g)).comp
        (L.geometricDilatationSourceCoordinateMap D m))
  rw [coordinates_comp]
  exact hn.symm

variable (l : ℕ) [NeZero l]
  (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
  (hg : orderOf g = l)

/-- The cyclic action through the faithful h tensor group. -/
def cyclicTensorHom : Multiplicative (ZMod l) →* L.tensorOrthogonalGroup (T := O) :=
  (L.smoothTensorPoints D m O).toMonoidHom.comp (CyclicPoint.hom l g hg)

theorem cyclicTensorHom_injective :
    Function.Injective (L.cyclicTensorHom D m O l g hg) :=
  (L.smoothTensorPoints D m O).injective.comp (CyclicPoint.hom_injective l g hg)

theorem cyclicTensorHom_generator :
    L.cyclicTensorHom D m O l g hg (Multiplicative.ofAdd (1 : ZMod l)) =
      L.smoothTensorPoints D m O g := by
  change L.smoothTensorPoints D m O (CyclicPoint.hom l g hg _) = _
  rw [CyclicPoint.hom_generator]

variable (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance cyclicIsometryResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance cyclicIsometryReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance cyclicIsometryReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- Complete lift now has faithful h action and exact order,
retaining the entire old field, scalar-root and reduction witness arrays. -/
theorem residualReducedKernelPoint_complete_isometry_field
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
                          L.reducedKernelIntegralModelPoint D m hm E q ∧ g ^ l = 1 ∧ orderOf g = l ∧
                            orderOf (L.smoothTensorPoints D m (AdjoinRoot p) g) = l ∧
                            (L.smoothTensorPoints D m (AdjoinRoot p) g) ^ l = 1 := by
  obtain ⟨E,hE,hF,hA,hs⟩ := L.residualReducedKernelPoint_complete_root_field D m hm K x l hl hne hx
  letI := hE
  letI := hF
  letI := hA
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hs⟩ := hs
  letI := hf
  letI := he
  letI := hr
  letI := hd
  obtain ⟨hv,hcomplete,ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder⟩ := hs
  let heq := L.smoothTensorPoints D m (AdjoinRoot p)
  exact ⟨E,hE,hF,hA,j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hv,hcomplete,
    ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder,
    (heq.orderOf_eq g).trans horder, by rw [← map_pow,hpow,map_one]⟩
end LocalDensityMass.BasedLattice
