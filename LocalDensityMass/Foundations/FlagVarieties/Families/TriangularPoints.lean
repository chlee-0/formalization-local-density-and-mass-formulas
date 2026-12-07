import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelRepresentationKernel
import LocalDensityMass.Foundations.Unipotence.TriangularPointSolvability

/-! Chevalley representation over every scheme and ANY ordered basis. Both triangular equations give a solvable represented image
and, via the proved kernel, a solvable point subgroup.
A basis adapted to an arbitrary complete flag remains a separate obligation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance triangularPointsCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance triangularPointsCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance triangularPointsCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance triangularPointsFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance triangularPointsFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance triangularPointsFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance triangularPointsGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0


/-- The representation in ANY chosen basis of same carrier,
retaining both inverse arrays over the entire Gamma of every scheme. -/
def quotientFieldBorelTriangularArrays {N : ℕ}
    (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) →*
      NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) K) (NaiveOrthogonal.globalRing X) :=
  (LoweringBasis.pointConjugateMulEquiv (L.quotientFieldBorelLineBasis D m hm K)
    c (NaiveOrthogonal.globalRing X)).toMonoidHom.comp
      ((NaiveOrthogonal.schemePointsMulEquiv 0 X).toMonoidHom.comp
        (SchemeLinear.testPoints _ (L.quotientFieldBorelLineBasis D m hm K)
          (L.quotientFieldBorelLineRepresentation D m hm K) X))

/-- Both arrays are the old represented arrays after scalar
basis change, without changing the representation or its carrier. -/
theorem quotientFieldBorelTriangularArrays_projections {N : ℕ}
    (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (L.quotientFieldBorelTriangularArrays D m hm K c X p).matrix =
      LoweringBasis.conjugate (L.quotientFieldBorelLineBasis D m hm K) c
        (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.schemePointsMulEquiv 0 X
          (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)).matrix ∧
    (L.quotientFieldBorelTriangularArrays D m hm K c X p).inverse =
      LoweringBasis.conjugate (L.quotientFieldBorelLineBasis D m hm K) c
        (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.schemePointsMulEquiv 0 X
          (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)).inverse :=
  ⟨rfl,rfl⟩

/-- Exact kernel identity on every scheme in ANY basis. -/
theorem quotientFieldBorelTriangularArrays_identity_iff {N : ℕ}
    (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    L.quotientFieldBorelTriangularArrays D m hm K c X p = 1 ↔
      p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism = 1 := by
  let b := LoweringBasis.pointConjugateMulEquiv (L.quotientFieldBorelLineBasis D m hm K)
    c (NaiveOrthogonal.globalRing X)
  let e := NaiveOrthogonal.schemePointsMulEquiv (0 : Matrix
    (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) K) X
  change b (e (p ≫ _)) = 1 ↔ _
  rw [← map_one b,b.injective.eq_iff,← map_one e,e.injective.eq_iff]

/-- Change of basis and the Gamma equivalence do not enlarge the
representation kernel. No faithfulness of E→GL is needed. -/
theorem quotientFieldBorelTriangularArrays_kernel_solvable {N : ℕ}
    (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    Group.IsSolvable (L.quotientFieldBorelTriangularArrays D m hm K c X).ker := by
  let f := SchemeLinear.testPoints _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) X
  let e := (NaiveOrthogonal.schemePointsMulEquiv (0 : Matrix
    (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) K) X)
  let b := LoweringBasis.pointConjugateMulEquiv (L.quotientFieldBorelLineBasis D m hm K)
    c (NaiveOrthogonal.globalRing X)
  letI : Group.IsSolvable f.ker :=
    L.quotientFieldBorelRepresentation_pointKernel_solvable D m hm K X
  change Group.IsSolvable (b.toMonoidHom.comp (e.toMonoidHom.comp f)).ker
  haveI : Group.IsSolvable (e.toMonoidHom.comp f).ker :=
    SolvableRepresentationKernel.postcompose_kernel_solvable f e.toMonoidHom e.injective
  exact SolvableRepresentationKernel.postcompose_kernel_solvable
    (e.toMonoidHom.comp f) b.toMonoidHom b.injective

/-- Both triangular arrays imply solvability of the represented IMAGE on every scheme. Only the displayed equations are assumed. -/
theorem quotientFieldBorelTriangularArrays_image_solvable {N : ℕ}
    (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (H : Subgroup (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)))
    (hH : ∀ p ∈ H,
      TriangularPoints.upper (L.quotientFieldBorelTriangularArrays D m hm K c X p).matrix ∧
      TriangularPoints.upper (L.quotientFieldBorelTriangularArrays D m hm K c X p).inverse) :
    Group.IsSolvable (H.map (L.quotientFieldBorelTriangularArrays D m hm K c X)) :=
  TriangularPoints.image_solvable _ H hH

/-- The source subgroup is solvable from both triangular equations in
ANY basis. This discharges the earlier image-solvability premise in
this case, without identifying the representation as an embedding. -/
theorem quotientFieldBorelTriangularArrays_subgroup_solvable {N : ℕ}
    (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (H : Subgroup (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)))
    (hH : ∀ p ∈ H,
      TriangularPoints.upper (L.quotientFieldBorelTriangularArrays D m hm K c X p).matrix ∧
      TriangularPoints.upper (L.quotientFieldBorelTriangularArrays D m hm K c X p).inverse) :
    Group.IsSolvable H := by
  letI := L.quotientFieldBorelTriangularArrays_kernel_solvable D m hm K c X
  letI := L.quotientFieldBorelTriangularArrays_image_solvable D m hm K c X H hH
  exact SolvableRepresentationKernel.subgroup_solvable
    (L.quotientFieldBorelTriangularArrays D m hm K c X) H

end LocalDensityMass.BasedLattice
