import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityFppfQuotient

/-! Residual H0 and restriction of same invariant
quotient residual factor. Connectedness is derived, not supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance residualIdentityRCommRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance residualIdentityRAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance residualIdentityAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance residualIdentityAmbientAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance residualIdentityAmbientAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m
local instance residualIdentityAmbientGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance residualIdentityGGroup : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance residualIdentityGAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance residualIdentityQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance residualIdentityHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance residualIdentityHAffine : IsAffine (L.residualProductTarget D).left :=
  (L.residualProduct_geometry D).1
local instance residualIdentityHFinite : LocallyOfFiniteType (L.residualProductTarget D).hom :=
  (L.residualProduct_geometry D).2

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- Residue field Gtilde0 connectedness descends from its retained
geometric fibre through the true surjective field pullback. -/
theorem identityKernel_connected : ConnectedSpace (L.identityKernelObject D m).left := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  letI : Surjective b := ⟨fun x => ⟨IsLocalRing.closedPoint _,Subsingleton.elim _ _⟩⟩
  letI : Surjective (pullback.fst (L.identityKernelObject D m).hom b) :=
    by infer_instance
  let i := LeftTensorGroup.iso (k := κ) (L.identityKernelRing D m) (AlgebraicClosure κ)
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m)).left :=
    L.identityKernel_geometricallyConnected D m
  letI : ConnectedSpace ((Over.pullback b).obj (L.identityKernelObject D m)).left :=
    i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous
  letI : ConnectedSpace (pullback (L.identityKernelObject D m).hom b : Scheme) :=
    inferInstanceAs (ConnectedSpace ((Over.pullback b).obj (L.identityKernelObject D m)).left)
  exact (pullback.fst (L.identityKernelObject D m).hom b).surjective.connectedSpace
    (pullback.fst (L.identityKernelObject D m).hom b).continuous
local instance residualIdentityGConnected : ConnectedSpace (L.identityKernelObject D m).left :=
  L.identityKernel_connected D m

/-- Same Spec(B) is connected by the pi surjection. -/
theorem identityRightInvariantObject_connected :
    ConnectedSpace (L.identityRightInvariantObject D m hm).left := by
  letI := (L.identityRightInvariantProjection_flat_surjective D m hm).2
  exact (L.identityRightInvariantProjection D m hm).left.surjective.connectedSpace
    (L.identityRightInvariantProjection D m hm).left.continuous
local instance residualIdentityQConnected : ConnectedSpace (L.identityRightInvariantObject D m hm).left :=
  L.identityRightInvariantObject_connected D m hm

/-- Identity component of the same full residual product H.
The full ideal and base-field component construction are retained. -/
abbrev residualIdentityRing :=
  ComponentGalois.identityRing (K := AlgebraicClosure κ) (L.residualProductTarget D)
def residualIdentityObject : Over (NaiveOrthogonal.Base (A := κ)) :=
  ComponentGalois.identityObject (K := AlgebraicClosure κ) (L.residualProductTarget D)
def residualIdentityGroup : GrpObj (L.residualIdentityObject D) :=
  ComponentGalois.identityGroup (K := AlgebraicClosure κ) (L.residualProductTarget D)
local instance residualIdentityOwnGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D

def residualIdentityInclusion : L.residualIdentityObject D ⟶ L.residualProductTarget D :=
  ComponentGalois.identityInclusion (K := AlgebraicClosure κ) (L.residualProductTarget D)
omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem residualIdentityInclusion_isMonHom : IsMonHom (L.residualIdentityInclusion D) :=
  ComponentGalois.identityInclusion_isMonHom _
omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem residualIdentityInclusion_open : IsOpenImmersion (L.residualIdentityInclusion D).left :=
  ComponentGalois.identityInclusion_open _
omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem residualIdentityInclusion_closed : IsClosedImmersion (L.residualIdentityInclusion D).left :=
  ComponentGalois.identityInclusion_closed _
local instance residualIdentityOwnHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D
local instance residualIdentityOwnOpen : IsOpenImmersion (L.residualIdentityInclusion D).left := L.residualIdentityInclusion_open D
local instance residualIdentityOwnClosed : IsClosedImmersion (L.residualIdentityInclusion D).left := L.residualIdentityInclusion_closed D
local instance residualIdentityOwnMono : Mono (L.residualIdentityInclusion D) := Over.mono_of_mono_left _

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem residualIdentity_connected : ConnectedSpace (L.residualIdentityObject D).left :=
  ComponentGalois.identity_connected (K := AlgebraicClosure κ) _

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The H0 has its connected scalar identity fibre. -/
theorem residualIdentity_geometricallyConnected :
    ConnectedSpace (PrimeSpectrum (AlgebraicClosure κ ⊗[κ] L.residualIdentityRing D)) :=
  ComponentGalois.identity_geometricallyConnected (K := AlgebraicClosure κ) _

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem residualIdentity_geometry : IsAffine (L.residualIdentityObject D).left ∧
    LocallyOfFiniteType (L.residualIdentityObject D).hom := by
  refine ⟨inferInstanceAs (IsAffine (Spec _)),?_⟩
  have he : (L.residualIdentityInclusion D).left ≫ (L.residualProductTarget D).hom =
      (L.residualIdentityObject D).hom := (L.residualIdentityInclusion D).w
  rw [← he]
  infer_instance

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- Same residual product is Smooth over residue field, by reduced finite-type group geometry rather than a smoothness hypothesis. -/
theorem residualProduct_smooth : Smooth (L.residualProductTarget D).hom := by
  letI := L.residualProduct_reduced D
  exact FiniteFieldReducedGroupSmooth.smooth _

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- H0 is Smooth over the same base field. -/
theorem residualIdentity_smooth : Smooth (L.residualIdentityObject D).hom := by
  letI := L.residualProduct_smooth D
  exact ComponentGalois.identity_smooth (K := AlgebraicClosure κ) _

local instance residualIdentityMapHom : IsMonHom (L.identityResidualMap D m hm) :=
  by
    letI := L.identityKernelInclusion_isMonHom D m
    letI := L.residualProductMap_isMonHom D m hm
    exact CategoryTheory.instIsMonHomComp _ _
local instance residualIdentityFullFactorHom : IsMonHom (L.identityRightInvariantResidualFactor D m hm) :=
  L.identityRightInvariantResidualFactor_isMonHom D m hm

/-- Gtilde0-to-H0 restriction. No factor certificate. -/
def identityResidualMapToIdentity : L.identityKernelObject D m ⟶ L.residualIdentityObject D :=
  ConnectedOpenSubgroup.factor (L.residualIdentityInclusion D) (L.identityResidualMap D m hm)
theorem identityResidualMapToIdentity_triangle :
    L.identityResidualMapToIdentity D m hm ≫ L.residualIdentityInclusion D =
      L.identityResidualMap D m hm := ConnectedOpenSubgroup.factor_triangle _ _
theorem identityResidualMapToIdentity_isMonHom : IsMonHom (L.identityResidualMapToIdentity D m hm) :=
  ConnectedOpenSubgroup.factor_isMonHom _ _

/-- Same quotient residual group factor lands in H0. -/
def identityRightInvariantResidualIdentityFactor :
    L.identityRightInvariantObject D m hm ⟶ L.residualIdentityObject D :=
  ConnectedOpenSubgroup.factor (L.residualIdentityInclusion D)
    (L.identityRightInvariantResidualFactor D m hm)
theorem identityRightInvariantResidualIdentityFactor_triangle :
    L.identityRightInvariantResidualIdentityFactor D m hm ≫ L.residualIdentityInclusion D =
      L.identityRightInvariantResidualFactor D m hm := ConnectedOpenSubgroup.factor_triangle _ _
theorem identityRightInvariantResidualIdentityFactor_isMonHom :
    IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) :=
  ConnectedOpenSubgroup.factor_isMonHom _ _

/-- The entire quotient triangle commutes into H0. -/
theorem identityRightInvariantResidualIdentityFactor_source :
    L.identityRightInvariantProjection D m hm ≫ L.identityRightInvariantResidualIdentityFactor D m hm =
      L.identityResidualMapToIdentity D m hm := by
  apply (cancel_mono (L.residualIdentityInclusion D)).mp
  rw [Category.assoc,L.identityRightInvariantResidualIdentityFactor_triangle,
    L.identityRightInvariantResidualFactor_triangle,L.identityResidualMapToIdentity_triangle]
  rfl

/-- No other H0 factor can have the same whole triangle. -/
theorem identityRightInvariantResidualIdentityFactor_unique
    (q : L.identityRightInvariantObject D m hm ⟶ L.residualIdentityObject D)
    (hq : L.identityRightInvariantProjection D m hm ≫ q = L.identityResidualMapToIdentity D m hm) :
    q = L.identityRightInvariantResidualIdentityFactor D m hm := by
  apply (cancel_mono (L.residualIdentityInclusion D)).mp
  rw [L.identityRightInvariantResidualIdentityFactor_triangle]
  apply L.identityRightInvariantResidualFactor_unique D m hm
  rw [← Category.assoc,hq,L.identityResidualMapToIdentity_triangle]
  rfl

local instance residualIdentityFactorHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) :=
  L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm

/-- Quotient-to-H0 point group map on every scheme test. -/
def identityRightInvariantResidualIdentityPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.identityRightInvariantObject D m hm) →*
      (X ⟶ L.residualIdentityObject D) :=
  GroupSchemeKernel.pointHom (L.identityRightInvariantResidualIdentityFactor D m hm) X

/-- The whole triangle holds on every scheme, including
nonaffine/nonreduced tests, without geometry premises on Gamma(X). -/
theorem identityRightInvariantResidualIdentityFactor_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    L.identityRightInvariantResidualIdentityPoints D m hm X
      (p ≫ L.identityRightInvariantProjection D m hm) =
      p ≫ L.identityResidualMapToIdentity D m hm := by
  change (p ≫ L.identityRightInvariantProjection D m hm) ≫
    L.identityRightInvariantResidualIdentityFactor D m hm = _
  rw [Category.assoc,L.identityRightInvariantResidualIdentityFactor_source]

/-- All-scheme H0 point group maps commute with every test pullback. -/
theorem identityRightInvariantResidualIdentityPoints_natural
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : X ⟶ Y)
    (p : Y ⟶ L.identityRightInvariantObject D m hm) :
    L.identityRightInvariantResidualIdentityPoints D m hm X (f ≫ p) =
      f ≫ L.identityRightInvariantResidualIdentityPoints D m hm Y p := by
  change (f ≫ p) ≫ L.identityRightInvariantResidualIdentityFactor D m hm =
    f ≫ p ≫ L.identityRightInvariantResidualIdentityFactor D m hm
  exact Category.assoc _ _ _

end LocalDensityMass.BasedLattice
