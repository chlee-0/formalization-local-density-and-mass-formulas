import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitOverlapTransition
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceGlue
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceOverlap
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPairLocalized
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] overlapCentralQGroup overlapCentralQAffine overlapCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] overlapFieldQGroup overlapFieldQAffine overlapFieldQFT
open RepresentationProjectiveCharts TopologicalSpace
variable [IsAlgClosed K]
attribute [local instance] overlapGLGroup overlapOrbitMono overlapChartMono
  overlapSourceAffine overlapSourceFlat overlapSourceSurjective
  overlapOppositeAffine overlapOppositeFlat overlapOppositeSurjective

/-- Full datum supplies the old family and its proved triangles internally. -/
def quotientFieldBorelOrbitGlueData : Scheme.GlueData.{u} :=
  orbitSliceGlueData (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b)

variable (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))

/-- All four datum components are the same slices, overlaps and maps. -/
theorem quotientFieldBorelOrbitGlueData_components :
    (L.quotientFieldBorelOrbitGlueData D m hm K).U ⟨i⟩ =
      (L.quotientFieldBorelOrbitSlice D m hm K i).left ∧
    (L.quotientFieldBorelOrbitGlueData D m hm K).V (⟨i⟩,⟨j⟩) =
      (L.quotientFieldBorelOrbitOverlap D m hm K i j).left ∧
    (L.quotientFieldBorelOrbitGlueData D m hm K).f ⟨i⟩ ⟨j⟩ =
      (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j).left ∧
    (L.quotientFieldBorelOrbitGlueData D m hm K).t ⟨i⟩ ⟨j⟩ =
      (L.quotientFieldBorelOrbitOverlapTransition D m hm K i j).left :=
  orbitSliceGlueData_components (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i j

theorem quotientFieldBorelOrbitGlueInclusion_diagonal :
    IsIso (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i i).left :=
  orbitSliceGlueInclusion_diagonal (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i

def quotientFieldBorelOrbitGlueTransition := orbitSliceGlueTransition (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i j l

theorem quotientFieldBorelOrbitGlueTransition_fac :
    L.quotientFieldBorelOrbitGlueTransition D m hm K i j l ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (L.quotientFieldBorelOrbitOverlapTransition D m hm K i j).left :=
  orbitSliceGlueTransition_fac (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i j l

theorem quotientFieldBorelOrbitGlueTransition_cocycle :
    L.quotientFieldBorelOrbitGlueTransition D m hm K i j l ≫
      L.quotientFieldBorelOrbitGlueTransition D m hm K j l i ≫
        L.quotientFieldBorelOrbitGlueTransition D m hm K l i j = 𝟙 _ :=
  orbitSliceGlueTransition_cocycle (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i j l

/-- The gluing, with global quotient and projectivity still separate. -/
def quotientFieldBorelOrbitGlued : Scheme := orbitSliceGlued (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b)

def quotientFieldBorelOrbitGluedChart :
    (L.quotientFieldBorelOrbitSlice D m hm K i).left ⟶
      L.quotientFieldBorelOrbitGlued D m hm K := orbitSliceGluedChart (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i

theorem quotientFieldBorelOrbitGluedChart_open :
    IsOpenImmersion (L.quotientFieldBorelOrbitGluedChart D m hm K i) :=
  orbitSliceGluedChart_open (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i

theorem quotientFieldBorelOrbitGluedChart_jointly_surjective
    (x : L.quotientFieldBorelOrbitGlued D m hm K) :
    ∃ (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
      (y : (L.quotientFieldBorelOrbitSlice D m hm K i).left),
        L.quotientFieldBorelOrbitGluedChart D m hm K i y = x :=
  orbitSliceGluedChart_jointly_surjective (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) x

theorem quotientFieldBorelOrbitGluedChart_overlap :
    (L.quotientFieldBorelOrbitOverlapTransition D m hm K i j).left ≫
      (L.quotientFieldBorelOrbitOverlapInclusion D m hm K j i).left ≫
        L.quotientFieldBorelOrbitGluedChart D m hm K j =
      (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j).left ≫
        L.quotientFieldBorelOrbitGluedChart D m hm K i :=
  orbitSliceGluedChart_overlap (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i j

theorem quotientFieldBorelOrbitGluedChart_isPullback :
    IsPullback (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j).left
      ((L.quotientFieldBorelOrbitOverlapTransition D m hm K i j).left ≫
        (L.quotientFieldBorelOrbitOverlapInclusion D m hm K j i).left)
      (L.quotientFieldBorelOrbitGluedChart D m hm K i)
      (L.quotientFieldBorelOrbitGluedChart D m hm K j) :=
  orbitSliceGluedChart_isPullback (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i j

def quotientFieldBorelOrbitGluedBase :
    L.quotientFieldBorelOrbitGlued D m hm K ⟶ NaiveOrthogonal.Base (A := K) :=
  orbitSliceGluedBase (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b)

theorem quotientFieldBorelOrbitGluedChart_base :
    L.quotientFieldBorelOrbitGluedChart D m hm K i ≫
      L.quotientFieldBorelOrbitGluedBase D m hm K =
        (L.quotientFieldBorelOrbitSlice D m hm K i).hom :=
  orbitSliceGluedChart_base (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (fun a b => L.quotientFieldBorelOrbitOverlapTransition D m hm K a b) (fun a b => L.quotientFieldBorelOrbitOverlapTransition_old D m hm K a b) i

def quotientFieldBorelOrbitGluedOver : Over (NaiveOrthogonal.Base (A := K)) :=
  Over.mk (L.quotientFieldBorelOrbitGluedBase D m hm K)

end LocalDensityMass.BasedLattice
