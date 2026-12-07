import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentFunctoriality

/-! The terminal successor comparison is an isomorphism, hence gives
an equivalence of same geometric component groups. Both inverse laws are derived
from smooth tests and the universal property. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Inverse of the successor comparison, constructed at a genuinely
smooth terminal stage with no inverse/isomorphism certificate. -/
def terminalSuccessorInverse (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
      affine (A := A) (L.geometricDilatationStage D (m + 1)).carrier := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).2.2
  exact (L.geometricDilatationSource_smoothSchemeHomEquiv D (m + 1)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)).symm
    (L.geometricDilatationSourceComparisonOver D m)

/-- The entire naive diagram commutes for the constructed terminal inverse. -/
theorem terminalSuccessorInverse_source (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.terminalSuccessorInverse D m hm ≫
      L.geometricDilatationSourceComparisonOver D (m + 1) =
        L.geometricDilatationSourceComparisonOver D m := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).2.2
  exact (L.geometricDilatationSource_smoothSchemeHomEquiv D (m + 1)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)).apply_symm_apply _

/-- Both inverse laws follow from smooth-test comparison injection. -/
theorem terminalSuccessorInverse_comp (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.terminalSuccessorInverse D m hm ≫ L.successorComparison D m = 𝟙 _ ∧
      L.successorComparison D m ≫ L.terminalSuccessorInverse D m hm = 𝟙 _ := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).2.2
  letI := (L.geometricDilatationStage_terminalSmooth D (m + 1) (hm.trans (Nat.le_succ m))).2.2
  constructor
  · apply (L.geometricDilatationSource_smoothSchemeHomEquiv D m
      (affine (A := A) (L.geometricDilatationStage D m).carrier)).injective
    change (_ ≫ _) ≫ L.geometricDilatationSourceComparisonOver D m = (𝟙 _) ≫ _
    rw [Category.assoc, successorComparison_source,
      terminalSuccessorInverse_source, Category.id_comp]
  · apply (L.geometricDilatationSource_smoothSchemeHomEquiv D (m + 1)
      (affine (A := A) (L.geometricDilatationStage D (m + 1)).carrier)).injective
    change (_ ≫ _) ≫ L.geometricDilatationSourceComparisonOver D (m + 1) = (𝟙 _) ≫ _
    rw [Category.assoc, terminalSuccessorInverse_source,
      successorComparison_source, Category.id_comp]

/-- Retained terminal successor map, not an unrelated model iso. -/
def terminalSuccessorIso (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    affine (A := A) (L.geometricDilatationStage D (m + 1)).carrier ≅
      affine (A := A) (L.geometricDilatationStage D m).carrier where
  hom := L.successorComparison D m
  inv := L.terminalSuccessorInverse D m hm
  hom_inv_id := (L.terminalSuccessorInverse_comp D m hm).2
  inv_hom_id := (L.terminalSuccessorInverse_comp D m hm).1

/-- Geometric base change retains both entire inverse laws. -/
def geometricTerminalSuccessorIso (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.geometricModelGroup D (m + 1) ≅ L.geometricModelGroup D m :=
  (Over.pullback (geometricResidueMap (A := A) D)).mapIso
    (L.terminalSuccessorIso D m hm)

/-- Same terminal component group, with true corrected inverse. -/
def componentTerminalSuccessorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI := L.geometricGroupObject D (m + 1)
    letI := L.geometricGroupObject D m
    L.geometricComponentGroup D (m + 1) ≃* L.geometricComponentGroup D m := by
  letI := L.geometricGroupObject D (m + 1)
  letI := L.geometricGroupObject D m
  letI : IsMonHom (L.geometricTerminalSuccessorIso D m hm).hom :=
    L.geometricSuccessorComparison_isMonHom D m
  exact ComponentPointGroup.isoEquiv (L.geometricTerminalSuccessorIso D m hm)

/-- The equivalence retains the entire successor map. -/
theorem componentTerminalSuccessorEquiv_apply (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (c : L.geometricComponentGroup D (m + 1)) :
    L.componentTerminalSuccessorEquiv D m hm c = L.componentSuccessorMap D m c := rfl

/-- Terminal equivalence preserves the canonical reflected values. -/
theorem componentTerminalSuccessorEquiv_reflection (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentTerminalSuccessorEquiv D m hm
      (L.reflectionComponentElement D (m + 1) j hj) =
        L.reflectionComponentElement D m j hj :=
  L.reflectionComponentElement_successor D m j hj

end BasedLattice
end LocalDensityMass
