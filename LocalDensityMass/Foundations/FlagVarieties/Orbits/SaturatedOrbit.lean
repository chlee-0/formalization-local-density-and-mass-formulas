import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedOrbit
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

/-! Scalar-saturated orbit and whole inverse-character graph stabilizer.
No projective replacement, represented quotient or covering premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance borelSaturatedCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelSaturatedCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelSaturatedCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelSaturatedFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelSaturatedFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelSaturatedFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]




local instance borelSaturatedGLGroup : GrpObj (Unitriangular.glObject K 1) :=
  NaiveOrthogonal.groupObject 0


open RepresentationProjectiveCharts
local instance saturatedBorelMono : Mono (L.quotientFieldBorel D m hm K).inclusion := by
  constructor
  intro X p q h
  exact Over.OverMorphism.ext ((cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp (congrArg (fun t => t.left) h))

def quotientFieldBorelSaturatedConeAction := saturatedConeAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K)

def quotientFieldBorelSaturatedConeOrbit := saturatedConeOrbit (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K)

def quotientFieldBorelSaturatedPuncturedOrbit := saturatedPuncturedOrbit (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

def quotientFieldBorelSaturatedStabilizerGraph := saturatedStabilizerGraph (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K)

theorem quotientFieldBorelSaturatedConeAction_on_tests {X : Over (NaiveOrthogonal.Base (A := K))}
    (s : X ⟶ Unitriangular.glObject K 1) (p : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))
    (q : X ⟶ L.quotientFieldBorelCone D m hm K) :
    lift (lift s p) q ≫ L.quotientFieldBorelSaturatedConeAction D m hm K = saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s p q :=
  saturatedConeAction_on_tests (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s p q

theorem quotientFieldBorelSaturatedConeAction_unitor :
    (η[Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ L.quotientFieldBorelCone D m hm K) ≫
      L.quotientFieldBorelSaturatedConeAction D m hm K = (λ_ _).hom :=
  saturatedConeAction_unitor (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K)

theorem quotientFieldBorelSaturatedConeAction_associator :
    (μ[Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ L.quotientFieldBorelCone D m hm K) ≫
      L.quotientFieldBorelSaturatedConeAction D m hm K =
    (α_ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) _).hom ≫
      ((Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ◁ L.quotientFieldBorelSaturatedConeAction D m hm K) ≫ L.quotientFieldBorelSaturatedConeAction D m hm K :=
  saturatedConeAction_associator (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K)

theorem quotientFieldBorelSaturatedPointAction_one {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldBorelCone D m hm K) :
    saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) 1 1 q = q :=
  saturatedPointAction_one (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) q

theorem quotientFieldBorelSaturatedPointAction_mul {X : Over (NaiveOrthogonal.Base (A := K))}
    (s t : X ⟶ Unitriangular.glObject K 1) (p z : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))
    (q : X ⟶ L.quotientFieldBorelCone D m hm K) :
    saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (s*t) (p*z) q =
      saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s p (saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) t z q) :=
  saturatedPointAction_mul (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s t p z q

theorem quotientFieldBorelSaturatedPointAction_inverse {X : Over (NaiveOrthogonal.Base (A := K))}
    (s : X ⟶ Unitriangular.glObject K 1) (p : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))
    (q : X ⟶ L.quotientFieldBorelCone D m hm K) :
    saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s p (saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s⁻¹ p⁻¹ q) = q ∧
    saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s⁻¹ p⁻¹ (saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s p q) = q :=
  saturatedPointAction_inverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s p q

theorem quotientFieldBorelSaturatedConeOrbit_on_tests {X : Over (NaiveOrthogonal.Base (A := K))}
    (s : X ⟶ Unitriangular.glObject K 1) (p : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    lift s p ≫ L.quotientFieldBorelSaturatedConeOrbit D m hm K = coneRescale (L.quotientFieldBorelLineBasis D m hm K) (scalarUnitEquiv X s).val
      (p ≫ coneOrbit (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K)) :=
  saturatedConeOrbit_on_tests (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) s p

theorem quotientFieldBorelSaturatedConeOrbit_action {X : Over (NaiveOrthogonal.Base (A := K))}
    (s : X ⟶ Unitriangular.glObject K 1) (p : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    lift s p ≫ L.quotientFieldBorelSaturatedConeOrbit D m hm K = saturatedPointAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) s p
      (conePoint (L.quotientFieldBorelLineBasis D m hm K) X (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K))) :=
  saturatedConeOrbit_action (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) s p

theorem quotientFieldBorelSaturatedPuncturedOrbit_triangle :
    L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K ≫ puncturedConeInclusion (L.quotientFieldBorelLineBasis D m hm K) = L.quotientFieldBorelSaturatedConeOrbit D m hm K :=
  saturatedPuncturedOrbit_triangle (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

theorem quotientFieldBorelSaturatedStabilizerGraph_projections :
    L.quotientFieldBorelSaturatedStabilizerGraph D m hm K ≫ fst _ _ =
      (L.quotientFieldBorelLineCharacter D m hm K)⁻¹ ∧
    L.quotientFieldBorelSaturatedStabilizerGraph D m hm K ≫ snd _ _ = (L.quotientFieldBorel D m hm K).inclusion :=
  saturatedStabilizerGraph_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K)

theorem quotientFieldBorelSaturatedStabilizerGraph_mono : Mono (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) :=
  saturatedStabilizerGraph_mono (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K)

theorem quotientFieldBorelSaturatedStabilizerGraph_on_tests {X : Over (NaiveOrthogonal.Base (A := K))} (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    h ≫ L.quotientFieldBorelSaturatedStabilizerGraph D m hm K =
      lift (h ≫ L.quotientFieldBorelLineCharacter D m hm K)⁻¹ (h ≫ (L.quotientFieldBorel D m hm K).inclusion) :=
  saturatedStabilizerGraph_on_tests (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) h

theorem quotientFieldBorelSaturatedStabilizerGraph_fixes {X : Over (NaiveOrthogonal.Base (A := K))} (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    (h ≫ L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) ≫ L.quotientFieldBorelSaturatedConeOrbit D m hm K =
      conePoint (L.quotientFieldBorelLineBasis D m hm K) X (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K)) :=
  saturatedStabilizerGraph_fixes (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) h

theorem quotientFieldBorelSaturatedConeOrbit_stabilizer (X : Over (NaiveOrthogonal.Base (A := K)))
    (s : X ⟶ Unitriangular.glObject K 1) (p : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    lift s p ≫ L.quotientFieldBorelSaturatedConeOrbit D m hm K = conePoint (L.quotientFieldBorelLineBasis D m hm K) X (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K)) ↔
      ∃! h : X ⟶ (L.quotientFieldBorel D m hm K).object, h ≫ L.quotientFieldBorelSaturatedStabilizerGraph D m hm K = lift s p :=
  saturatedConeOrbit_stabilizer (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) X s p

end LocalDensityMass.BasedLattice
