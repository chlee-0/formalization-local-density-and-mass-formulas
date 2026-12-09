import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisIdentityGeometryCore

/-! Geometric connected slices and whole finite-etale map detection restrict
an ambient conjugation to the identity component. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  [LocallyOfFiniteType E.hom]
local instance conjugationIdentityGroup : GrpObj (identityObject (K := K) E) := identityGroup _
local instance conjugationIdentityHom : IsMonHom (identityInclusion (K := K) E) := identityInclusion_isMonHom _
local instance conjugationIdentityOpen : IsOpenImmersion (identityInclusion (K := K) E).left := identityInclusion_open _
local instance conjugationIdentityClosed : IsClosedImmersion (identityInclusion (K := K) E).left := identityInclusion_closed _
local instance conjugationTargetGroup : GrpObj (invariantScheme (K := K) E) := targetGroup _

/-- The geometric identity fibre, viewed over the base field. -/
def identitySliceObject : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (pullback.snd (identityObject (K := K) E).hom
    (GroupFiberNeighborhood.scalarBaseMap (A := k) K) ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) K)
def identitySliceProjection : identitySliceObject (K := K) E ⟶ identityObject (K := K) E :=
  Over.homMk (pullback.fst _ _) pullback.condition
def identitySliceBase : identitySliceObject (K := K) E ⟶ AffineEtaleReduction.affine (A := k) K :=
  Over.homMk (pullback.snd _ _) rfl

/-- Every geometric point has its true scalar-fibre lift. -/
def identitySlicePoint (p : AffineEtaleReduction.affine (A := k) K ⟶ identityObject (K := K) E) :
    AffineEtaleReduction.affine (A := k) K ⟶ identitySliceObject (K := K) E :=
  Over.homMk (pullback.lift p.left (𝟙 _) (by simp [GroupFiberNeighborhood.scalarBaseMap])) (by
    change pullback.lift _ _ _ ≫ (pullback.snd _ _ ≫ _) = _
    rw [← Category.assoc,pullback.lift_snd,Category.id_comp]
    rfl)

theorem identitySlicePoint_projection (p : AffineEtaleReduction.affine (A := k) K ⟶ identityObject (K := K) E) :
    identitySlicePoint E p ≫ identitySliceProjection E = p := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _
theorem identitySlicePoint_base (p : AffineEtaleReduction.affine (A := k) K ⟶ identityObject (K := K) E) :
    identitySlicePoint E p ≫ identitySliceBase E = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd _ _ _

/-- Connectedness is that of the scalar quotient, not a product
connectedness assumption or a connectedness premise on arbitrary tests. -/
theorem identitySlice_connected : ConnectedSpace (identitySliceObject (K := K) E).left := by
  let i := LeftTensorGroup.iso (k := k) (identityRing (K := K) E) K
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := K) (K ⊗[k] identityRing (K := K) E)).left :=
    identity_geometricallyConnected (K := K) E
  exact i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous

variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
  (i : E ⟶ G) [IsMonHom i] [Mono i]
  (c : G ⊗ identityObject (K := K) E ⟶ E)
  (hc : c ≫ i = fst _ _ * (snd _ _ ≫ identityInclusion (K := K) E ≫ i) * (fst _ _)⁻¹)

/-- A fixed ambient geometric point defines a whole scheme slice. -/
def identityConjugationSlice (g : AffineEtaleReduction.affine (A := k) K ⟶ G) :
    identitySliceObject (K := K) E ⟶ E :=
  lift (identitySliceBase E ≫ g) (identitySliceProjection E) ≫ c

omit [GrpObj G] in
/-- Both scalar-fibre projections identify the entire slice point value. -/
theorem identityConjugationSlice_point
    (g : AffineEtaleReduction.affine (A := k) K ⟶ G)
    (p : AffineEtaleReduction.affine (A := k) K ⟶ identityObject (K := K) E) :
    identitySlicePoint E p ≫ identityConjugationSlice E c g = lift g p ≫ c := by
  change (identitySlicePoint E p ≫ lift _ _) ≫ c = _
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,lift_fst,← Category.assoc,identitySlicePoint_base,Category.id_comp,lift_fst]
  · rw [Category.assoc,lift_snd,identitySlicePoint_projection,lift_snd]

include i hc in
/-- The true identity point is fixed by every geometric conjugation slice. -/
theorem identityConjugationSlice_one (g : AffineEtaleReduction.affine (A := k) K ⟶ G) :
    identitySlicePoint E 1 ≫ identityConjugationSlice E c g = 1 := by
  rw [identityConjugationSlice_point]
  apply (cancel_mono i).mp
  rw [Category.assoc,hc,MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,
    lift_fst,← Category.assoc,lift_snd,MonObj.one_comp,MonObj.one_comp,mul_one,mul_inv_cancel]

include i hc in
/-- Connected geometric slices land in the clopen identity fibre. -/
theorem identityConjugationSlice_range (g : AffineEtaleReduction.affine (A := k) K ⟶ G) :
    Set.range (identityConjugationSlice E c g).left ⊆ Set.range (identityInclusion (K := K) E).left := by
  letI := identitySlice_connected (K := K) E
  let f := identityConjugationSlice E c g
  let j := identityInclusion (K := K) E
  have hp : IsClopen (f.left ⁻¹' Set.range j.left) :=
    (show IsClopen (Set.range j.left) from
      ⟨j.left.isClosedEmbedding.isClosed_range,j.left.isOpenEmbedding.isOpen_range⟩).preimage f.left.continuous
  have hn : (f.left ⁻¹' Set.range j.left).Nonempty := by
    refine ⟨(identitySlicePoint E 1).left (IsLocalRing.closedPoint K),
      (1 : AffineEtaleReduction.affine (A := k) K ⟶ identityObject (K := K) E).left (IsLocalRing.closedPoint K),?_⟩
    exact congrArg (fun a : AffineEtaleReduction.affine (A := k) K ⟶ E => a.left (IsLocalRing.closedPoint K))
      ((MonObj.one_comp j).trans (identityConjugationSlice_one E i c hc g).symm)
  rintro y ⟨x,rfl⟩
  have h := hp.eq_univ hn
  have hx : x ∈ f.left ⁻¹' Set.range j.left := by rw [h]; trivial
  exact hx

/-- A whole slice factor, constructed from topology and the old open
immersion, with no supplied factor or group compatibility certificate. -/
def identityConjugationSliceFactor (g : AffineEtaleReduction.affine (A := k) K ⟶ G) :
    identitySliceObject (K := K) E ⟶ identityObject (K := K) E :=
  Over.homMk (IsOpenImmersion.lift (identityInclusion (K := K) E).left (identityConjugationSlice E c g).left
    (identityConjugationSlice_range E i c hc g)) (by
      have hj : (identityInclusion (K := K) E).left ≫ E.hom = (identityObject (K := K) E).hom := (identityInclusion (K := K) E).w
      rw [← hj,← Category.assoc,IsOpenImmersion.lift_fac]
      exact (identityConjugationSlice E c g).w)

theorem identityConjugationSliceFactor_triangle (g : AffineEtaleReduction.affine (A := k) K ⟶ G) :
    identityConjugationSliceFactor E i c hc g ≫ identityInclusion (K := K) E = identityConjugationSlice E c g := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

include i hc in
/-- Every geometric pair has identity component value. -/
theorem identityConjugation_field_identity
    (g : AffineEtaleReduction.affine (A := k) K ⟶ G)
    (p : AffineEtaleReduction.affine (A := k) K ⟶ identityObject (K := K) E) :
    (lift g p ≫ c) ≫ componentProjection (K := K) E = 1 := by
  rw [← identityConjugationSlice_point E c g p]
  rw [Category.assoc,← identityConjugationSliceFactor_triangle E i c hc g,
    Category.assoc,identityInclusion_identity,MonObj.comp_one,MonObj.comp_one]

include i hc in
/-- Full finite-etale map detection gives the entire ambient conjugation
identity equation, without reducedness of this product or any test. -/
theorem identityConjugation_identity [IsAffine G.left] [LocallyOfFiniteType G.hom] :
    c ≫ componentProjection (K := K) E = 1 := by
  letI : IsAffine (identityObject (K := K) E).left := inferInstanceAs (IsAffine (Spec _))
  letI := identityInclusion_closed (K := K) E
  haveI : LocallyOfFiniteType (identityObject (K := K) E).hom := by
    have he : (identityInclusion (K := K) E).left ≫ E.hom = (identityObject (K := K) E).hom := (identityInclusion (K := K) E).w
    rw [← he]
    infer_instance
  letI : IsAffine ((𝟭 Scheme).obj G.left) := inferInstanceAs (IsAffine G.left)
  letI : IsAffine ((𝟭 Scheme).obj (identityObject (K := K) E).left) := inferInstanceAs (IsAffine (identityObject (K := K) E).left)
  letI : IsAffine ((Functor.fromPUnit (NaiveOrthogonal.Base (A := k))).obj G.right) :=
    inferInstanceAs (IsAffine (NaiveOrthogonal.Base (A := k)))
  letI : IsAffineHom G.hom := isAffineHom_of_isAffine G.hom
  haveI : IsAffine (G ⊗ identityObject (K := K) E).left := by
    change IsAffine (pullback G.hom (identityObject (K := K) E).hom : Scheme)
    infer_instance
  haveI : LocallyOfFiniteType (G ⊗ identityObject (K := K) E).hom := by
    change LocallyOfFiniteType (pullback.fst G.hom (identityObject (K := K) E).hom ≫ G.hom)
    infer_instance
  apply invariant_scheme_maps_ext (K := K) E (G ⊗ identityObject E) _ _
  intro p
  rw [MonObj.comp_one,← Category.assoc]
  have he : lift (p ≫ fst _ _) (p ≫ snd _ _) = p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst,lift_snd]
  rw [← he]
  exact identityConjugation_field_identity E i c hc _ _

include i hc in
/-- All-scheme identity fibre constructs the ambient conjugation
factor and its whole triangle, uniquely. -/
theorem identityConjugation_existsUnique [IsAffine G.left] [LocallyOfFiniteType G.hom] :
    ∃! c0 : G ⊗ identityObject (K := K) E ⟶ identityObject (K := K) E,
      c0 ≫ identityInclusion (K := K) E = c :=
  identity_allScheme_factor E _ c (identityConjugation_identity E i c hc)

end LocalDensityMass.ComponentGalois

namespace LocalDensityMass.GroupConjugation
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {H G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [GrpObj G]
  (j : H ⟶ G) [IsMonHom j]
  (c : G ⊗ H ⟶ H)
  (hc : c ≫ j = fst _ _ * (snd _ _ ≫ j) * (fst _ _)⁻¹)

include c hc in
/-- A universal conjugation factor gives normality on every scheme
test, with no reducedness, affineness or finite-type premise on that test. -/
theorem pointImage_normal (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom j X).range.Normal := by
  constructor
  intro u hu g
  obtain ⟨q,hq⟩ := hu
  let v : X ⟶ G ⊗ H := lift g q
  let τ : (G ⊗ H ⟶ G) →* (X ⟶ G) :=
    { toFun p := v ≫ p
      map_one' := MonObj.comp_one _
      map_mul' _ _ := MonObj.comp_mul _ _ _ }
  have h := congrArg τ hc
  rw [τ.map_mul,τ.map_mul,τ.map_inv] at h
  have hf : τ (fst G H) = g := by
    change lift g q ≫ fst G H = g
    exact lift_fst _ _
  have hs : τ (snd G H ≫ j) = u := by
    change v ≫ (snd G H ≫ j) = u
    rw [← Category.assoc,lift_snd]
    exact hq
  rw [hf,hs] at h
  refine ⟨v ≫ c,?_⟩
  change (v ≫ c) ≫ j = _
  rw [Category.assoc]
  exact h
end LocalDensityMass.GroupConjugation
