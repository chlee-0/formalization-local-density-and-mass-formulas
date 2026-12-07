import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentUnitriangularEmbedding
import LocalDensityMass.Geometry.Residual.GeometricResidualIdentityExclusion

/-! Same H0 excludes universally rational-unipotent normal images,
including geometric test groups defined only over the receiving closed field.
Embeddings are constructed internally, not supplied as a hypothesis. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance unipotentExclusionIdentityGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D
variable (E : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]

/-- Whole residue field normal unipotent images vanish. The closed
unitriangular embedding is derived from universal rational unipotence. -/
theorem residualIdentity_unipotent_normal_eq_one (hE : SchemeLinear.IsUnipotent E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) : f = 1 :=
  L.residualIdentity_unitriangular_normal_eq_one D E
    (SchemeLinear.closed_unitriangular_embedding_of_unipotent κ E hE) f hn

/-- The normal subgroup is the unit scheme, with unit inverse. -/
def residualIdentityUnipotentNormalSubgroupIso (hE : SchemeLinear.IsUnipotent E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f] [Mono f]
    (hn : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    E ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) :=
  L.residualIdentityUnitriangularNormalSubgroupIso D E
    (SchemeLinear.closed_unitriangular_embedding_of_unipotent κ E hE) f hn

omit [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- Ordinary Smooth test geometry supplies its own FT and reducedness. -/
theorem residualIdentity_smooth_unipotent_normal_eq_one [Smooth E.hom]
    (hE : SchemeLinear.IsUnipotent E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) : f = 1 := by
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  exact L.residualIdentity_unipotent_normal_eq_one D E hE f hn

variable {K : Type u} [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
  (Z : Over (NaiveOrthogonal.Base (A := K))) [GrpObj Z]
  [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsReduced Z.left]

omit E [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- The geometric fibre of same H0 excludes every reduced affine FT
universally rational-unipotent normal image. Z and its representations need
no kappa-model; its closed group embedding is constructed internally. -/
theorem residualIdentity_geometric_unipotent_normal_eq_one (hZ : SchemeLinear.IsUnipotent Z)
    (f : Z ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal) :
    f = 1 :=
  L.residualIdentity_geometric_unitriangular_normal_eq_one D Z
    (SchemeLinear.closed_unitriangular_embedding_of_unipotent K Z hZ) f hn

omit E [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- Whole geometric normal-unipotent triviality retains every scheme test. -/
theorem residualIdentity_geometric_unipotent_normal_allScheme (hZ : SchemeLinear.IsUnipotent Z)
    (f : Z ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal)
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ Z) : p ≫ f = 1 := by
  rw [L.residualIdentity_geometric_unipotent_normal_eq_one D Z hZ f hn,MonObj.comp_one]

omit E [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- A geometric normal unipotent mono subgroup is the unit scheme. -/
def residualIdentityGeometricUnipotentNormalSubgroupIso (hZ : SchemeLinear.IsUnipotent Z)
    (f : Z ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f] [Mono f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal) :
    Z ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) :=
  L.residualIdentityGeometricUnitriangularNormalSubgroupIso D Z
    (SchemeLinear.closed_unitriangular_embedding_of_unipotent K Z hZ) f hn

omit E [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]
  [LocallyOfFiniteType Z.hom] [IsReduced Z.left] in
/-- Smooth geometric tests derive FT/reducedness. Only universal
rational unipotence and ordinary normal point-image geometry are received. -/
theorem residualIdentity_geometric_smooth_unipotent_normal_eq_one [Smooth Z.hom]
    (hZ : SchemeLinear.IsUnipotent Z)
    (f : Z ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal) :
    f = 1 := by
  letI : IsReduced Z.left := AffineReducedField.smooth_reduced Z
  exact L.residualIdentity_geometric_unipotent_normal_eq_one D Z hZ f hn
end LocalDensityMass.BasedLattice
