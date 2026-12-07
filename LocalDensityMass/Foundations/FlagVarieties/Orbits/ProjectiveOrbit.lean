import LocalDensityMass.Foundations.Representations.RepresentationProjectiveOrbit
import LocalDensityMass.Foundations.FlagVarieties.Families.Line
import LocalDensityMass.Foundations.FlagVarieties.Families.SolvableFlags

/-! Same Borel primitive-line orbit and exact all-scheme fibres.
This does not construct a projective scheme or quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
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
local instance borelProjectiveCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelProjectiveCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelProjectiveCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelProjectiveFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelProjectiveFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelProjectiveFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


/-- Coordinates of the same Chevalley vector in its basis. -/
def quotientFieldBorelProjectiveVector :
    Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)) → K :=
  (L.quotientFieldBorelLineBasis D m hm K).repr
    (L.quotientFieldBorelLineVector D m hm K)

/-- Primitivity is derived from the nonzero vector. -/
theorem quotientFieldBorelProjectiveVector_primitive :
    PrimitiveProjective.Primitive (L.quotientFieldBorelProjectiveVector D m hm K) := by
  apply PrimitiveProjective.primitive_of_ne_zero
  intro h
  apply L.quotientFieldBorelLineVector_ne_zero D m hm K
  apply (L.quotientFieldBorelLineBasis D m hm K).repr.injective
  ext i
  exact congrFun h i

/-- Both scalar coordinate descriptions retain the same old line. -/
theorem quotientFieldBorelProjectiveVector_scalar
    (T : Type u) [CommRing T] [Algebra K T] :
    PrimitiveLine.extend T (L.quotientFieldBorelProjectiveVector D m hm K) =
      ClosedSubgroup.alternatingLineCoordinates
        (jSub := (L.quotientFieldBorel D m hm K).inclusion) T := by
  funext i
  exact L.quotientFieldBorelLineCoordinates_scalar D m hm K T i

/-- The primitive class of the same line over the global ring. -/
def quotientFieldBorelProjectiveBase
    (X : Over (NaiveOrthogonal.Base (A := K))) :=
  RepresentationProjectiveOrbit.baseClass
    (L.quotientFieldBorelProjectiveVector D m hm K)
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K) X

/-- The orbit value on every scheme test. -/
def quotientFieldBorelProjectiveOrbit
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :=
  RepresentationProjectiveOrbit.orbitClass _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K)
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K) X p

/-- Projective class stabilizer is EXACTLY the same old Borel lift.
No affine/reduced/normal test premise,including empty schemes. -/
theorem quotientFieldBorelProjectiveOrbit_stabilizer
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    L.quotientFieldBorelProjectiveOrbit D m hm K X p =
      L.quotientFieldBorelProjectiveBase D m hm K X ↔
    ∃! q : X ⟶ (L.quotientFieldBorel D m hm K).object,
      q ≫ (L.quotientFieldBorel D m hm K).inclusion = p := by
  rw [quotientFieldBorelProjectiveOrbit,quotientFieldBorelProjectiveBase,
    RepresentationProjectiveOrbit.orbitClass_eq_base_iff,
    L.quotientFieldBorelProjectiveVector_scalar D m hm K]
  exact L.quotientFieldBorelLine_stabilizer_allScheme D m hm K X p

/-- Every pair of orbit values has the inverse-difference Borel fibre. -/
theorem quotientFieldBorelProjectiveOrbit_fibres
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p q : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    L.quotientFieldBorelProjectiveOrbit D m hm K X p =
      L.quotientFieldBorelProjectiveOrbit D m hm K X q ↔
    ∃! b : X ⟶ (L.quotientFieldBorel D m hm K).object,
      b ≫ (L.quotientFieldBorel D m hm K).inclusion = q⁻¹*p := by
  change RepresentationProjectiveOrbit.orbitClass _ _ _ _ _ X p =
    RepresentationProjectiveOrbit.orbitClass _ _ _ _ _ X q ↔ _
  rw [RepresentationProjectiveOrbit.orbitClass_eq_iff_difference]
  exact L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K X (q⁻¹*p)

/-- Every scheme map preserves the orbit class. -/
theorem quotientFieldBorelProjectiveOrbit_natural
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y)
    (p : Y ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    PrimitiveProjective.map (NaiveOrthogonal.globalPullback f).toRingHom
      (L.quotientFieldBorelProjectiveOrbit D m hm K Y p) =
    L.quotientFieldBorelProjectiveOrbit D m hm K X (f ≫ p) :=
  RepresentationProjectiveOrbit.orbitClass_natural _ _ _ _ _ f p


/-- Same orbit coefficients have unit whole coordinate ideal. -/
theorem quotientFieldBorelProjectiveOrbit_coordinate_ideal :
    Ideal.span (Set.range (RepresentationOrbit.coefficients _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldBorelProjectiveVector D m hm K))) = ⊤ :=
  RepresentationProjectiveOrbit.coefficients_span_eq_top _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

/-- Every prime of the same true Q_K has a nonvanishing orbit coordinate. -/
theorem quotientFieldBorelProjectiveOrbit_coordinate_cover
    (p : PrimeSpectrum (NaiveOrthogonal.globalRing
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)))) :
    ∃ i,RepresentationOrbit.coefficients _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldBorelProjectiveVector D m hm K) i ∉ p.asIdeal :=
  RepresentationProjectiveOrbit.exists_coefficient_not_mem _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K) p


/-- Lie--Kolchin PRODUCES a primitive class fixed by every scalar Borel point.
No supplied line/weight/eigenbasis. The receiver may be zero or nonreduced. -/
theorem quotientFieldBorel_exists_fixed_primitive_class
    {V : Type u} [AddCommGroup V] [Module K V] [Nontrivial V] {d : ℕ}
    (b : Module.Basis (Fin d) K V)
    (r : SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object b) :
    ∃ v : V, ∃ hv : PrimitiveProjective.Primitive (b.repr v),v ≠ 0 ∧
      ∀ (T : Type u) [CommRing T] [Algebra K T]
        (p : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object),
        PrimitiveProjective.act (RepresentationProjectiveOrbit.arrayUnit (SchemeLinear.matrixPoints _ b r T p))
          (PrimitiveProjective.point (PrimitiveLine.extend T (b.repr v))
            (PrimitiveProjective.primitive_map (algebraMap K T) hv)) =
          PrimitiveProjective.point (PrimitiveLine.extend T (b.repr v))
            (PrimitiveProjective.primitive_map (algebraMap K T) hv) := by
  obtain ⟨v,a,hv,_,_,_,ha⟩ := L.quotientFieldBorel_exists_all_scalar_line D m hm K b r
  have hprim : PrimitiveProjective.Primitive (b.repr v) := by
    apply PrimitiveProjective.primitive_of_ne_zero
    intro h
    apply hv
    apply b.repr.injective
    ext i
    simpa only [map_zero,Finsupp.zero_apply,Pi.zero_apply] using congrFun h i
  refine ⟨v,hprim,hv,?_⟩
  intro T _ _ p
  apply RepresentationProjectiveOrbit.fixed_class_of_pure_operator _ b r T p v hprim
    (AffineEtaleReduction.coordinates _ (p ≫ (ComponentAffine.globalIso _).hom) a)
  simpa only [one_mul] using ha T p 1

end LocalDensityMass.BasedLattice
