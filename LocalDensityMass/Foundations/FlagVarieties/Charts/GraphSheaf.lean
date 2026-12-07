import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagSeparated
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphSheaf

/-! Split graph sheaf kernels at every whole chart point. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace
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
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]


variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))

variable (X : Over (NaiveOrthogonal.Base (A := K)))
  (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)

/-- Graph sheaf on every Scheme test, via canonical affinization. -/
abbrev quotientFieldGraphSheaf :=
  SubspaceGraphChart.pulledGraphSheaf (I := Fin (Module.finrank K W))
    (NaiveOrthogonal.globalRing X) X.left.toSpecΓ

/-- The same whole tensor carrier, as a sheaf on the test Scheme. -/
abbrev quotientFieldGraphCarrierSheaf :=
  SubspaceGraphChart.pulledCarrierSheaf (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K)
    (NaiveOrthogonal.globalRing X) X.left.toSpecΓ

abbrev quotientFieldGraphQuotientSheaf :=
  SubspaceGraphChart.pulledQuotientSheaf (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (NaiveOrthogonal.globalRing X) X.left.toSpecΓ

def quotientFieldGraphSheafInclusion :
    L.quotientFieldGraphSheaf D m hm K W X ⟶ L.quotientFieldGraphCarrierSheaf D m hm K X :=
  SubspaceGraphChart.pulledGraphSheafInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates q) X.left.toSpecΓ

def quotientFieldGraphSheafRetraction :
    L.quotientFieldGraphCarrierSheaf D m hm K X ⟶ L.quotientFieldGraphSheaf D m hm K W X :=
  SubspaceGraphChart.pulledGraphSheafRetraction (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (NaiveOrthogonal.globalRing X) X.left.toSpecΓ

def quotientFieldGraphSheafProjection :
    L.quotientFieldGraphCarrierSheaf D m hm K X ⟶ L.quotientFieldGraphQuotientSheaf D m hm K W X :=
  SubspaceGraphChart.pulledGraphSheafProjection (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates q) X.left.toSpecΓ

def quotientFieldGraphSheafSection :
    L.quotientFieldGraphQuotientSheaf D m hm K W X ⟶ L.quotientFieldGraphCarrierSheaf D m hm K X :=
  SubspaceGraphChart.pulledGraphSheafSection (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (NaiveOrthogonal.globalRing X) X.left.toSpecΓ

/-- The graph inclusion has a sheaf retraction on every Scheme. -/
theorem quotientFieldGraphSheaf_retraction :
    L.quotientFieldGraphSheafInclusion D m hm K W X q ≫
      L.quotientFieldGraphSheafRetraction D m hm K W X = 𝟙 _ :=
  SubspaceGraphChart.pulledGraphSheaf_retraction _ _ _ _

theorem quotientFieldGraphSheaf_zero :
    L.quotientFieldGraphSheafInclusion D m hm K W X q ≫
      L.quotientFieldGraphSheafProjection D m hm K W X q = 0 :=
  SubspaceGraphChart.pulledGraphSheaf_zero _ _ _ _

theorem quotientFieldGraphSheaf_section :
    L.quotientFieldGraphSheafSection D m hm K W X ≫
      L.quotientFieldGraphSheafProjection D m hm K W X q = 𝟙 _ :=
  SubspaceGraphChart.pulledGraphSheaf_section _ _ _ _

theorem quotientFieldGraphSheaf_split :
    L.quotientFieldGraphSheafRetraction D m hm K W X ≫
      L.quotientFieldGraphSheafInclusion D m hm K W X q +
      L.quotientFieldGraphSheafProjection D m hm K W X q ≫
        L.quotientFieldGraphSheafSection D m hm K W X = 𝟙 _ :=
  SubspaceGraphChart.pulledGraphSheaf_split _ _ _ _

/-- Every whole module-sheaf test factors uniquely iff the quotient kills it. -/
theorem quotientFieldGraphSheaf_lift_iff (M : X.left.Modules)
    (f : M ⟶ L.quotientFieldGraphCarrierSheaf D m hm K X) :
    (∃! g : M ⟶ L.quotientFieldGraphSheaf D m hm K W X,
      g ≫ L.quotientFieldGraphSheafInclusion D m hm K W X q = f) ↔
      f ≫ L.quotientFieldGraphSheafProjection D m hm K W X q = 0 :=
  SubspaceGraphChart.pulledGraphSheaf_lift_iff _ _ _ _ M f

/-- The same graph inclusion is the whole sheaf kernel. -/
def quotientFieldGraphSheafKernel :
    IsLimit (KernelFork.ofι (L.quotientFieldGraphSheafInclusion D m hm K W X q)
      (L.quotientFieldGraphSheaf_zero D m hm K W X q)) :=
  SubspaceGraphChart.pulledGraphSheaf_kernel _ _ _ _

/-- The coefficient embedding used in this sheaf is the whole old scalar graph. -/
theorem quotientFieldGraphSheaf_coefficientRange :
    LinearMap.range (SubspaceGraphChart.scalarEmbedding (L.quotientFieldSubspaceGraphBasis D m hm K W)
      (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates q)) =
        L.quotientFieldSubspaceGraph D m hm K W X q :=
  SubspaceGraphChart.scalarEmbedding_range _ _ _

/-- The coefficient quotient used in this sheaf has EXACTLY the old whole kernel. -/
theorem quotientFieldGraphSheaf_coefficientKernel :
    LinearMap.ker (SubspaceGraphChart.scalarQuotient (L.quotientFieldSubspaceGraphBasis D m hm K W)
      (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates q)) =
        L.quotientFieldSubspaceGraph D m hm K W X q :=
  SubspaceGraphChart.scalarQuotient_ker _ _ _

/-- A free frame on the coefficient affine scheme. No free-pullback theorem is assumed. -/
def quotientFieldGraphSheafCoefficientFreeIso :
    SubspaceGraphChart.graphSheaf (I := Fin (Module.finrank K W)) (NaiveOrthogonal.globalRing X) ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of (NaiveOrthogonal.globalRing X))).ringCatSheaf)
        (ULift.{u} (Fin (Module.finrank K W))) :=
  SubspaceGraphChart.graphSheafFreeIso _

/-- Whole scalar inclusion gives a unique whole sheaf inclusion on every Scheme. -/
theorem quotientFieldGraphSheaf_incidence_lift
    (U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (r : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K U)
    (h : L.quotientFieldSubspaceGraph D m hm K W X q ≤
      L.quotientFieldSubspaceGraph D m hm K U X r) :
    ∃! g : L.quotientFieldGraphSheaf D m hm K W X ⟶ L.quotientFieldGraphSheaf D m hm K U X,
      g ≫ L.quotientFieldGraphSheafInclusion D m hm K U X r =
        L.quotientFieldGraphSheafInclusion D m hm K W X q :=
  SubspaceGraphChart.pulledGraphSheaf_incidence_lift _ _ _ _ _ _ h

variable (U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
  (r : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K U)
  (h : L.quotientFieldSubspaceGraph D m hm K W X q =
    L.quotientFieldSubspaceGraph D m hm K U X r)

/-- Same whole scalar family gives a sheaf Iso over same carrier. -/
def quotientFieldGraphSheafIsoOfEq :
    L.quotientFieldGraphSheaf D m hm K W X ≅ L.quotientFieldGraphSheaf D m hm K U X :=
  SubspaceGraphChart.pulledGraphSheafIsoOfEq _ _ _ _ _ _ h

theorem quotientFieldGraphSheafIsoOfEq_hom_inclusion :
    (L.quotientFieldGraphSheafIsoOfEq D m hm K W X q U r h).hom ≫
      L.quotientFieldGraphSheafInclusion D m hm K U X r =
        L.quotientFieldGraphSheafInclusion D m hm K W X q :=
  SubspaceGraphChart.pulledGraphSheafIsoOfEq_hom_inclusion _ _ _ _ _ _ h

theorem quotientFieldGraphSheafIsoOfEq_inv_inclusion :
    (L.quotientFieldGraphSheafIsoOfEq D m hm K W X q U r h).inv ≫
      L.quotientFieldGraphSheafInclusion D m hm K W X q =
        L.quotientFieldGraphSheafInclusion D m hm K U X r :=
  SubspaceGraphChart.pulledGraphSheafIsoOfEq_inv_inclusion _ _ _ _ _ _ h

/-- The whole-sheaf comparison maps satisfy the triple cocycle. -/
theorem quotientFieldGraphSheafIsoOfEq_cocycle
    (T : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (s : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K T)
    (h' : L.quotientFieldSubspaceGraph D m hm K U X r =
      L.quotientFieldSubspaceGraph D m hm K T X s) :
    (L.quotientFieldGraphSheafIsoOfEq D m hm K W X q U r h).hom ≫
      (L.quotientFieldGraphSheafIsoOfEq D m hm K U X r T s h').hom =
        (L.quotientFieldGraphSheafIsoOfEq D m hm K W X q T s (h.trans h')).hom :=
  SubspaceGraphChart.pulledGraphSheafIsoOfEq_cocycle _ _ _ _ _ _ _ _ h h'

end LocalDensityMass.BasedLattice
