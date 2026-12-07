import LocalDensityMass.Foundations.Representations.FiniteCoordinateRepresentation
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityFiniteStabilizer

/-! The same finite stabilizer carrier now has a finite
Gtilde0 scheme representation. Its entire action is the translation operator. No faithful or invariant-vector certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance repGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance repGAffine : IsAffine (L.identityKernelObject D m).left := inferInstanceAs (IsAffine (Spec _))
local instance repRGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.identityKernelObject D m))) := AffineFieldFlat.coordinateGroup _
local instance repNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance repNAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left := inferInstanceAs (IsAffine (Spec _))
local instance repSGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) := AffineFieldFlat.coordinateGroup _
local instance repCoordinateHom : IsMonHom
    (AffineEtaleReduction.affineMap (L.u0DefiningCoordinates D m hm)) := by
  letI := L.reducedKernelIdentityToIdentity_isMonHom D m hm
  exact AffineFieldFlat.coordinate_isMonHom _
local instance repCarrierFinite : Module.Finite κ (L.u0FiniteCoordinateCarrier D m hm) :=
  L.sepCarrierFinite D m hm

/-- A basis of same finite ambient carrier; rank zero is allowed. -/
def u0FiniteCoordinateBasis :
    Basis (Fin (Module.finrank κ (L.u0FiniteCoordinateCarrier D m hm))) κ
      (L.u0FiniteCoordinateCarrier D m hm) := by
  letI := L.sepRFinite D m hm
  exact AffineFiniteCoalgebraCore.basis (k := κ) (NaiveOrthogonal.globalRing (L.identityKernelObject D m))
    (L.u0DefiningGenerators D m hm)

/-- Gtilde0 group representation, from
its full coaction and Gamma-Spec isomorphism. -/
def u0FiniteSchemeRepresentation : SchemeLinear.Representation
    (L.identityKernelObject D m) (L.u0FiniteCoordinateBasis D m hm) := by
  letI := L.sepRFinite D m hm
  exact FiniteCoordinateModel.representation (k := κ) (L.identityKernelObject D m)
    (L.u0DefiningGenerators D m hm)

/-- The represented action is literally the old entire scalar translation
operator, for every receiving algebra. -/
theorem u0FiniteSchemeRepresentation_operators
    (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.identityKernelObject D m) :
    SchemeLinear.operators _ (L.u0FiniteCoordinateBasis D m hm)
      (L.u0FiniteSchemeRepresentation D m hm) T p =
    L.u0FiniteTranslationOperator D m hm T
      (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (L.identityKernelObject D m))
        (p ≫ (ComponentAffine.globalIso (L.identityKernelObject D m)).hom)) := by
  letI := L.sepRFinite D m hm
  exact FiniteCoordinateModel.operators_eq (k := κ) (L.identityKernelObject D m)
    (L.u0DefiningGenerators D m hm) T p

/-- Entire scalar naturality of the same old translation operators, now from
the scheme representation, with no receiving-ring geometry premise. -/
theorem u0FiniteSchemeRepresentation_natural
    {T U : Type u} [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
    (f : T →ₐ[κ] U) (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.identityKernelObject D m)
    (z : T ⊗[κ] L.u0FiniteCoordinateCarrier D m hm) :
    ScalarExtension.map f (SchemeLinear.operators _ (L.u0FiniteCoordinateBasis D m hm)
      (L.u0FiniteSchemeRepresentation D m hm) T p z) =
    SchemeLinear.operators _ (L.u0FiniteCoordinateBasis D m hm)
      (L.u0FiniteSchemeRepresentation D m hm) U (AffineEtaleReduction.affineMap f ≫ p)
      (ScalarExtension.map f z) :=
  SchemeLinear.operators_natural _ _ _ f p z

/-- Every U0 point and its inverse preserve the whole scalar-extended
ideal subspace under the represented Gtilde0 action. -/
theorem u0FiniteSchemeRepresentation_subgroup_stable
    (T : Type u) [CommRing T] [Algebra κ T]
    (q : AffineEtaleReduction.affine (A := κ) T ⟶ L.reducedKernelIdentityObject D m hm)
    (z : T ⊗[κ] L.u0FiniteIdealSpace D m hm) :
    SchemeLinear.operators _ (L.u0FiniteCoordinateBasis D m hm)
      (L.u0FiniteSchemeRepresentation D m hm) T (q ≫ L.reducedKernelIdentityToIdentity D m hm)
      (L.u0FiniteScalarInclusion D m hm T z) ∈
        LinearMap.range (L.u0FiniteScalarInclusion D m hm T) := by
  rw [u0FiniteSchemeRepresentation_operators]
  letI := L.sepRFinite D m hm
  apply (FiniteSubgroupStabilizer.scalar_stabilizer_iff
    (L.u0DefiningCoordinates D m hm) T
    (L.u0DefiningCoordinates_surjective D m hm) _).mpr _ z
  have hs := AffineFieldFlat.coordinate_square (L.reducedKernelIdentityToIdentity D m hm)
  have hf : AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (L.identityKernelObject D m))
      ((q ≫ L.reducedKernelIdentityToIdentity D m hm) ≫
        (ComponentAffine.globalIso (L.identityKernelObject D m)).hom) =
      (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))
        (q ≫ (ComponentAffine.globalIso (L.reducedKernelIdentityObject D m hm)).hom)).comp
          (L.u0DefiningCoordinates D m hm) := by
    rw [Category.assoc,← hs,← Category.assoc]
    exact AffineGlobalCoordinates.coordinates_postcomp _ _
  rw [hf]
  intro r hr
  change (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))
    (q ≫ (ComponentAffine.globalIso (L.reducedKernelIdentityObject D m hm)).hom))
    ((L.u0DefiningCoordinates D m hm) r) = 0
  rw [show (L.u0DefiningCoordinates D m hm) r = 0 from hr,map_zero]
/-- The group representation on every scheme test, with the
whole Gamma(X)-extended finite carrier and its matrix action. -/
def u0FiniteSchemePointOperator (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityKernelObject D m) :
    Module.End (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.globalRing X ⊗[κ] L.u0FiniteCoordinateCarrier D m hm) := by
  letI := L.sepRFinite D m hm
  exact FiniteCoordinateModel.schemeOperator (k := κ) (L.identityKernelObject D m)
    (L.u0DefiningGenerators D m hm) X p

/-- The entire scheme action is the same old translation operator. -/
theorem u0FiniteSchemePointOperator_eq (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityKernelObject D m) :
    L.u0FiniteSchemePointOperator D m hm X p =
    L.u0FiniteTranslationOperator D m hm (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) X
        (p ≫ (ComponentAffine.globalIso (L.identityKernelObject D m)).hom)) := by
  letI := L.sepRFinite D m hm
  exact FiniteCoordinateModel.schemeOperator_eq (k := κ) (L.identityKernelObject D m)
    (L.u0DefiningGenerators D m hm) X p

/-- The represented group action has EXACTLY the same whole-subspace
stabilizer on every scheme test: unique U0 lifts. -/
theorem u0FiniteSchemeRepresentation_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    (∀ z : NaiveOrthogonal.globalRing X ⊗[κ] L.u0FiniteIdealSpace D m hm,
      L.u0FiniteSchemePointOperator D m hm X p
        (L.u0FiniteScalarInclusion D m hm (NaiveOrthogonal.globalRing X) z) ∈
      LinearMap.range (L.u0FiniteScalarInclusion D m hm (NaiveOrthogonal.globalRing X))) ↔
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityToIdentity D m hm = p := by
  rw [u0FiniteSchemePointOperator_eq]
  exact L.u0FiniteScalarStabilizer_allScheme D m hm X p
end LocalDensityMass.BasedLattice
