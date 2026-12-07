import LocalDensityMass.Geometry.Smoothening.SmootheningGenericFiber
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpenBaseChange

/-! Connected-component classes of the geometric source fibre and
connected-family constancy for the same constructed smoothening. These are
classes in the topological connected-component quotient of the scheme;
no finite etale component group scheme or Cho-model identification is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct
namespace LocalDensityMass
universe u

/-- A scheme morphism maps a preconnected source into one connected component, with no discrete target or quotient certificate. -/
theorem scheme_connectedFamily_classes {X Y : Scheme.{u}} [PreconnectedSpace X]
    (f : X ⟶ Y) (x y : X) :
    ConnectedComponents.mk (f x) = ConnectedComponents.mk (f y) := by
  apply ConnectedComponents.coe_eq_coe'.mpr
  have h := (isPreconnected_univ (α := X)).image f f.continuous.continuousOn
  exact h.subset_connectedComponent ⟨y, Set.mem_univ _, rfl⟩
    ⟨x, Set.mem_univ _, rfl⟩

/-- A noetherian scheme has finitely many connected-component classes.
The proof uses its finite family of irreducible components, including empty
schemes, rather than finite rational-point detection. -/
theorem scheme_connectedComponents_finite (X : Scheme.{u}) [NoetherianSpace X] :
    Finite (ConnectedComponents X) := by
  classical
  letI : Fintype (irreducibleComponents X) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)).fintype
  let p (Z : irreducibleComponents X) : X := Z.property.1.nonempty.choose
  have hp (Z : irreducibleComponents X) : p Z ∈ Z.val :=
    Z.property.1.nonempty.choose_spec
  let q : irreducibleComponents X → ConnectedComponents X := fun Z => ConnectedComponents.mk (p Z)
  apply Finite.of_surjective q
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let Z : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  refine ⟨Z, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  exact Z.property.1.isConnected.isPreconnected.subset_connectedComponent
    mem_irreducibleComponent (hp Z)

namespace BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The geometric residue map is the same reduction followed by the
canonical inclusion into its algebraic closure. -/
def geometricResidueMap : Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶ Base (A := A) :=
  Spec.map (CommRingCat.ofHom ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction))

/-- The geometric special fibre of the retained stage. -/
def geometricFiber (m : ℕ) : Scheme.{u} :=
  pullback (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
    (geometricResidueMap (A := A) D)

/-- The topological quotient by connected components of that fibre.
A finite etale quotient scheme/group structure remains a separate theorem. -/
abbrev geometricComponents (m : ℕ) := ConnectedComponents (L.geometricFiber D m)

/-- Component class of every point of the geometric fibre. -/
def geometricComponentClass (m : ℕ) : L.geometricFiber D m →
    L.geometricComponents D m := ConnectedComponents.mk

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Geometric fibres are noetherian by the retained finite-type
carrier and tensor/Spec pullback, without a component certificate. -/
theorem geometricFiber_noetherian (m : ℕ) :
    NoetherianSpace (L.geometricFiber D m) := by
  let K := AlgebraicClosure κ
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  let R := (L.geometricDilatationStage D m).carrier
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  let e : K ⊗[A] R ≃ₐ[K] R ⊗[A] K := {
    __ := (Algebra.TensorProduct.comm A K R).toRingEquiv
    commutes' := fun k => by
      change (Algebra.TensorProduct.comm A K R) (k ⊗ₜ[A] (1 : R)) = (1 : R) ⊗ₜ[A] k
      exact Algebra.TensorProduct.comm_tmul (R := A) (A := K) (B := R) k (1 : R) }
  letI : Algebra.FiniteType K (R ⊗[A] K) := Algebra.FiniteType.equiv inferInstance e
  letI : IsNoetherianRing (R ⊗[A] K) := Algebra.FiniteType.isNoetherianRing K _
  exact (pullbackSpecIso A R K).hom.homeomorph.isInducing.noetherianSpace

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Finiteness belongs to the topological component quotient. The
finite etale quotient scheme and its group law are not inferred. -/
theorem geometricComponents_finite (m : ℕ) :
    Finite (L.geometricComponents D m) := by
  letI := L.geometricFiber_noetherian D m
  exact scheme_connectedComponents_finite _

/-- The unique lift on all smooth test schemes, using the proved same
comparison Hom equivalence. No lift or universal-property certificate. -/
def smoothFamilyLift (m : ℕ) (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ Over.mk (projection L.gram)) :
    X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier :=
  (L.geometricDilatationSource_smoothSchemeHomEquiv D m X).symm f

/-- The entire naive family is retained after lifting. -/
theorem smoothFamilyLift_comparison (m : ℕ) (X : Over (Base (A := A)))
    [Smooth X.hom] (f : X ⟶ Over.mk (projection L.gram)) :
    L.smoothFamilyLift D m X f ≫ L.geometricDilatationSourceComparisonOver D m = f :=
  (L.geometricDilatationSource_smoothSchemeHomEquiv D m X).apply_symm_apply f

/-- Base change of that lifted family to the geometric fibre. -/
def geometricFamilyMap (m : ℕ) (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ Over.mk (projection L.gram)) :
    pullback X.hom (geometricResidueMap (A := A) D) ⟶ L.geometricFiber D m :=
  ((Over.pullback (geometricResidueMap (A := A) D)).map (L.smoothFamilyLift D m X f)).left

/-- The connected-family criterion at the source: all geometric points
of a connected test fibre give the same connected-component class. -/
theorem smoothFamily_component_constant (m : ℕ) (X : Over (Base (A := A)))
    [Smooth X.hom] [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    (x y : (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)) :
    L.geometricComponentClass D m (L.geometricFamilyMap D m X f x) =
      L.geometricComponentClass D m (L.geometricFamilyMap D m X f y) :=
  scheme_connectedFamily_classes _ x y

/-- Reduction of an integral test section to its geometric
pullback. No point of a residue model is supplied. -/
def geometricSection (X : Over (Base (A := A)))
    (x : Over.mk (𝟙 (Base (A := A))) ⟶ X) :
    Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶
      pullback X.hom (geometricResidueMap (A := A) D) :=
  pullback.lift (geometricResidueMap (A := A) D ≫ x.left) (𝟙 _)
    (by rw [Category.assoc]; erw [x.w]; simp)

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The reduction preserves the entire integral section and field projection. -/
theorem geometricSection_fst (X : Over (Base (A := A)))
    (x : Over.mk (𝟙 (Base (A := A))) ⟶ X) :
    geometricSection D X x ≫
      pullback.fst X.hom (geometricResidueMap (A := A) D) =
        geometricResidueMap (A := A) D ≫ x.left := by
  exact pullback.lift_fst _ _ _

omit [IsAdicComplete (maximalIdeal A) A] in
theorem geometricSection_snd (X : Over (Base (A := A)))
    (x : Over.mk (𝟙 (Base (A := A))) ⟶ X) :
    geometricSection D X x ≫
      pullback.snd X.hom (geometricResidueMap (A := A) D) = 𝟙 _ := by
  exact pullback.lift_snd _ _ _

/-- The source connected-family criterion applies to reductions of all
integral sections, retaining their A-values and geometric field. -/
theorem smoothFamily_integralSections_component (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    (x y : Over.mk (𝟙 (Base (A := A))) ⟶ X)
    (z : Spec (CommRingCat.of (AlgebraicClosure κ))) :
    L.geometricComponentClass D m (L.geometricFamilyMap D m X f
      (geometricSection D X x z)) =
    L.geometricComponentClass D m (L.geometricFamilyMap D m X f
      (geometricSection D X y z)) :=
  L.smoothFamily_component_constant D m X f _ _

/-- Reduction commutes with composition of integral sections and the
same lifted family, preserving both pullback projections. -/
theorem geometricSection_family (m : ℕ) (X : Over (Base (A := A)))
    [Smooth X.hom] (f : X ⟶ Over.mk (projection L.gram))
    (x : Over.mk (𝟙 (Base (A := A))) ⟶ X) :
    geometricSection D X x ≫ L.geometricFamilyMap D m X f =
    geometricSection D (affine (A := A) (L.geometricDilatationStage D m).carrier)
      (x ≫ L.smoothFamilyLift D m X f) := by
  let b := geometricResidueMap (A := A) D
  let G := affine (A := A) (L.geometricDilatationStage D m).carrier
  let g : X ⟶ G := L.smoothFamilyLift D m X f
  let v : pullback X.hom b ⟶ pullback G.hom b := ((Over.pullback b).map g).left
  let s : Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶ pullback X.hom b :=
    geometricSection D X x
  have hvfst : v ≫ pullback.fst G.hom b = pullback.fst X.hom b ≫ g.left := by
    simp only [v, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hvsnd : v ≫ pullback.snd G.hom b = pullback.snd X.hom b := by
    simp only [v, Over.pullback_map_left]
    exact pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · have he : (s ≫ v) ≫ pullback.fst G.hom b = b ≫ (x ≫ g).left := calc
      (s ≫ v) ≫ pullback.fst G.hom b = s ≫ (v ≫ pullback.fst G.hom b) :=
        Category.assoc s v _
      _ = s ≫ (pullback.fst X.hom b ≫ g.left) := congrArg (fun q => s ≫ q) hvfst
      _ = (s ≫ pullback.fst X.hom b) ≫ g.left := (Category.assoc s _ g.left).symm
      _ = (b ≫ x.left) ≫ g.left :=
        congrArg (fun q => q ≫ g.left) (geometricSection_fst D X x)
      _ = b ≫ (x ≫ g).left := Category.assoc b x.left g.left
    exact he.trans (geometricSection_fst D G (x ≫ g)).symm
  · have he : (s ≫ v) ≫ pullback.snd G.hom b = 𝟙 _ :=
      (Category.assoc s v _).trans
        ((congrArg (fun q => s ≫ q) hvsnd).trans (geometricSection_snd D X x))
    exact he.trans (geometricSection_snd D G (x ≫ g)).symm

/-- If the integral family agrees with a given source section at an
anchor, all its geometric component classes equal that section's class.
The anchor equation is in the naive scheme, not a component premise. -/
theorem smoothFamily_anchor_component (m : ℕ) (X : Over (Base (A := A)))
    [Smooth X.hom]
    [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    (x x₀ : Over.mk (𝟙 (Base (A := A))) ⟶ X)
    (e : Over.mk (𝟙 (Base (A := A))) ⟶
      affine (A := A) (L.geometricDilatationStage D m).carrier)
    (h₀ : x₀ ≫ f = e ≫ L.geometricDilatationSourceComparisonOver D m)
    (z : Spec (CommRingCat.of (AlgebraicClosure κ))) :
    L.geometricComponentClass D m (L.geometricFamilyMap D m X f
      (geometricSection D X x z)) =
    L.geometricComponentClass D m (geometricSection D
      (affine (A := A) (L.geometricDilatationStage D m).carrier) e z) := by
  letI : Smooth (Over.mk (𝟙 (Base (A := A)))).hom := by
    change Smooth (𝟙 (Base (A := A)))
    infer_instance
  have he : x₀ ≫ L.smoothFamilyLift D m X f = e := by
    apply (L.geometricDilatationSource_smoothSchemeHomEquiv D m
      (Over.mk (𝟙 (Base (A := A))))).injective
    change (x₀ ≫ L.smoothFamilyLift D m X f) ≫ _ = e ≫ _
    rw [Category.assoc, smoothFamilyLift_comparison, h₀]
  rw [L.smoothFamily_integralSections_component D m X f x x₀ z]
  rw [← Scheme.Hom.comp_apply, geometricSection_family, he]
  rfl

/-- The identity section specializes the anchor criterion: a naive identity value forces the whole connected family into the identity
component of the retained group. No component-group law is assumed. -/
theorem smoothFamily_identity_component (m : ℕ) (X : Over (Base (A := A)))
    [Smooth X.hom]
    [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    (x x₀ : Over.mk (𝟙 (Base (A := A))) ⟶ X)
    (h₀ : letI := NaiveOrthogonal.groupObject L.gram
      x₀ ≫ f = MonObj.one)
    (z : Spec (CommRingCat.of (AlgebraicClosure κ))) :
    L.geometricComponentClass D m (L.geometricFamilyMap D m X f
      (geometricSection D X x z)) =
    L.geometricComponentClass D m (geometricSection D
      (affine (A := A) (L.geometricDilatationStage D m).carrier) MonObj.one z) := by
  letI := NaiveOrthogonal.groupObject L.gram
  let hcmp := L.geometricDilatationSourceComparison_isMonHom D m
  exact L.smoothFamily_anchor_component D m X f x x₀ MonObj.one
    (h₀.trans hcmp.one_hom.symm) z

/-- Each supported reflection family has integral geometric fiber, hence connected
geometric fiber. Its lift has constant component class. -/
theorem reflectionFamily_component_constant (m j : ℕ)
    (hj : j ∈ L.residualIndices D)
    (x y : (pullback (L.reflectionOpenProjection D.uniformizer j
      D.uniformizer_irreducible.ne_zero) (geometricResidueMap (A := A) D) : Scheme)) :
    let X := Over.mk (L.reflectionOpenProjection D.uniformizer j D.uniformizer_irreducible.ne_zero)
    letI : Smooth X.hom := L.reflectionOpenProjection_smooth _ _ _
    let f : X ⟶ Over.mk (projection L.gram) :=
      Over.homMk (L.reflectionNaiveMorphism D.uniformizer j D.uniformizer_irreducible.ne_zero)
        (L.reflectionNaiveMorphism_over _ _ _)
    L.geometricComponentClass D m (L.geometricFamilyMap D m X f x) =
      L.geometricComponentClass D m (L.geometricFamilyMap D m X f y) := by
  let X := Over.mk (L.reflectionOpenProjection D.uniformizer j D.uniformizer_irreducible.ne_zero)
  letI : Smooth X.hom := L.reflectionOpenProjection_smooth _ _ _
  letI : IsIntegral (pullback X.hom (geometricResidueMap (A := A) D)) :=
    L.reflectionOpen_fieldFiber_integral D j hj (AlgebraicClosure κ)
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction)
  exact L.smoothFamily_component_constant D m X _ x y

end BasedLattice
end LocalDensityMass
