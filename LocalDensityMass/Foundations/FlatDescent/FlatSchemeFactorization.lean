import LocalDensityMass.Foundations.OrthogonalGroups.FlatOrthogonalGroup
import LocalDensityMass.Geometry.Smoothening.SmoothModelGroup

/-! The flat-scheme universal property of the affine closure.
Global sections have no base torsion by affine-local flatness and sheaf separation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace LocalDensityMass.NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] [IsDomain A]

/-- Restriction of global sections, with their given base-algebra structure. -/
def sectionScalarMap (X : Over (Base (A := A))) (U : X.left.Opens) :
    A →+* Γ(X.left, U) :=
  (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp
    (algebraMap A (globalRing X))

omit [IsDomain A] in
/-- Affine-local flatness applies to the scalar map, not a chosen algebra. -/
theorem sectionScalarMap_flat (X : Over (Base (A := A))) [Flat X.hom]
    (U : X.left.Opens) (hU : IsAffineOpen U) : (sectionScalarMap X U).Flat := by
  have h := X.hom.flat_appLE (isAffineOpen_top (Base (A := A))) hU
    (by simp only [Scheme.Hom.preimage_top]; exact le_top)
  have hi := RingHom.Flat.of_bijective
    (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.bijective
  have hc := hi.comp h
  have he : X.hom.appTop ≫
      X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op =
        X.hom.appLE ⊤ U (by simp only [Scheme.Hom.preimage_top]; exact le_top) := by
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.app_eq_appLE]
    exact X.hom.appLE_map (U := ⊤) (V := X.hom ⁻¹ᵁ ⊤) le_rfl
      (homOfLE (show U ≤ ⊤ from le_top)).op
  convert hc using 1
  ext a
  change (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)
    (globalHomEquiv X.left (CommRingCat.of A) X.hom a) = _
  rw [globalHomEquiv_eq]
  exact congrArg (fun f : Γ(Base (A := A), ⊤) ⟶ Γ(X.left, U) =>
    f ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) he

omit [IsDomain A] in
/-- The scalar sections commute with restriction to every smaller open. -/
theorem sectionScalarMap_restrict (X : Over (Base (A := A)))
    {U V : X.left.Opens} (hVU : V ≤ U) (a : A) :
    (X.left.presheaf.map (homOfLE hVU).op).hom (sectionScalarMap X U a) =
      sectionScalarMap X V a := by
  change X.left.presheaf.map (homOfLE hVU).op
    (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
      (algebraMap A (globalRing X) a)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

omit [IsDomain A] in
/-- Restriction maps compose on structure-sheaf sections. -/
theorem sectionRestriction_comp (X : Over (Base (A := A)))
    {U V W : X.left.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (s : Γ(X.left, U)) :
    (X.left.presheaf.map (homOfLE hWV).op).hom
      ((X.left.presheaf.map (homOfLE hVU).op).hom s) =
        (X.left.presheaf.map (homOfLE (hWV.trans hVU)).op).hom s := by
  change X.left.presheaf.map (homOfLE hWV).op
    (X.left.presheaf.map (homOfLE hVU).op s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

omit [IsDomain A] in
/-- Regular base scalars act injectively on sections over every open of a flat
scheme. The open need not be affine or quasi-compact. -/
theorem sectionScalarMap_mul_left_injective (X : Over (Base (A := A))) [Flat X.hom]
    (U : X.left.Opens) {a : A} (ha : IsRegular a) :
    Function.Injective (fun s : Γ(X.left, U) => sectionScalarMap X U a * s) := by
  intro s t h
  apply X.left.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  change V ≤ U at hVU
  letI : Algebra A Γ(X.left, V) := (sectionScalarMap X V).toAlgebra
  letI : Module.Flat A Γ(X.left, V) :=
    RingHom.flat_algebraMap_iff.mp (sectionScalarMap_flat X V hV)
  letI : Module.IsTorsionFree A Γ(X.left, V) := FlatClosure.torsionFree_of_flat A
  refine ⟨V, hVU, hxV, ?_⟩
  apply (Module.IsTorsionFree.isSMulRegular ha)
  change (sectionScalarMap X V a) * _ = (sectionScalarMap X V a) * _
  have he := congrArg (X.left.presheaf.map (homOfLE hVU).op).hom h
  rw [map_mul, map_mul, sectionScalarMap_restrict (U := U) (V := V) X hVU a] at he
  exact he

omit [IsDomain A] in
/-- Global sections of every flat A-scheme are torsion-free, without qcqs or finite type. -/
theorem globalRing_isTorsionFree (X : Over (Base (A := A))) [Flat X.hom] :
    Module.IsTorsionFree A (globalRing X) where
  isSMulRegular a ha := by
    simpa [IsSMulRegular, sectionScalarMap, Algebra.smul_def] using
      sectionScalarMap_mul_left_injective X ⊤ ha

variable {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- Factorization on arbitrary flat schemes, with no smooth-model formulation. -/
def flatSchemeLift (X : Over (Base (A := A))) [Flat X.hom]
    (f : X ⟶ Over.mk (projection H)) : X ⟶ Over.mk (flatClosureProjection H F) := by
  letI := globalRing_isTorsionFree X
  exact (affineOverHomEquiv (FlatClosureRing H F) X).symm
    (FlatClosure.lift A F (Ring H) (overHomEquiv H X f))

@[simp] theorem flatSchemeLift_comp (X : Over (Base (A := A))) [Flat X.hom]
    (f : X ⟶ Over.mk (projection H)) :
    flatSchemeLift H F X f ≫ FlatGroup.comparison H F = f := by
  letI := globalRing_isTorsionFree X
  apply (overHomEquiv H X).injective
  rw [FlatGroup.comparison_coordinates]
  change ((affineOverHomEquiv (FlatClosureRing H F) X)
    ((affineOverHomEquiv (FlatClosureRing H F) X).symm
      (FlatClosure.lift A F (Ring H) (overHomEquiv H X f)))).comp _ = _
  rw [Equiv.apply_symm_apply, FlatClosure.lift_quotientMap]

/-- Source unique flat-scheme factorization through the closed immersion. -/
theorem existsUnique_flatSchemeLift (X : Over (Base (A := A))) [Flat X.hom]
    (f : X ⟶ Over.mk (projection H)) :
    ∃! g : X ⟶ Over.mk (flatClosureProjection H F), g ≫ FlatGroup.comparison H F = f := by
  refine ⟨flatSchemeLift H F X f, flatSchemeLift_comp H F X f, ?_⟩
  intro g hg
  apply (affineOverHomEquiv (FlatClosureRing H F) X).injective
  apply AlgHom.ext
  intro c
  obtain ⟨r, rfl⟩ := FlatClosure.quotientMap_surjective A F (Ring H) c
  have he := congrArg (overHomEquiv H X) (hg.trans (flatSchemeLift_comp H F X f).symm)
  rw [FlatGroup.comparison_coordinates, FlatGroup.comparison_coordinates] at he
  exact congrArg (fun φ : Ring H →ₐ[A] globalRing X => φ r) he

/-- Source 473–475 in ordinary scheme morphisms: the structure equation on the
factor is forced by comparison. No affineness, qcqs, smoothness or finite type. -/
theorem existsUnique_flatClosureFactorization {X : Scheme.{u}}
    (s : X ⟶ Base (A := A)) [Flat s] (f : X ⟶ scheme H)
    (hf : f ≫ projection H = s) :
    ∃! g : X ⟶ flatClosureScheme H F, g ≫ flatClosureComparison H F = f := by
  letI : Flat (Over.mk s).hom := inferInstanceAs (Flat s)
  obtain ⟨g, hg, hu⟩ := existsUnique_flatSchemeLift H F (Over.mk s) (Over.homMk f hf)
  refine ⟨g.left, congrArg (fun k => k.left) hg, ?_⟩
  intro k hk
  have hks : k ≫ flatClosureProjection H F = s := by
    rw [← flatClosureComparison_over H F, ← Category.assoc, hk, hf]
  have he := hu (Over.homMk k hks) (by apply Over.OverMorphism.ext; exact hk)
  exact congrArg (fun k => k.left) he

/-- The source flat-scheme universal property as a natural bijection. -/
def flatSchemeHomEquiv (X : Over (Base (A := A))) [Flat X.hom] :
    (X ⟶ Over.mk (flatClosureProjection H F)) ≃ (X ⟶ Over.mk (projection H)) where
  toFun g := g ≫ FlatGroup.comparison H F
  invFun := flatSchemeLift H F X
  left_inv g := by
    obtain ⟨_, _, hu⟩ := existsUnique_flatSchemeLift H F X (g ≫ FlatGroup.comparison H F)
    exact (hu _ (flatSchemeLift_comp H F X _)).trans (hu g rfl).symm
  right_inv := flatSchemeLift_comp H F X

/-- Factorization commutes with every morphism between flat A-schemes. -/
theorem flatSchemeLift_natural {X Y : Over (Base (A := A))}
    [Flat X.hom] [Flat Y.hom] (g : X ⟶ Y) (f : Y ⟶ Over.mk (projection H)) :
    flatSchemeLift H F X (g ≫ f) = g ≫ flatSchemeLift H F Y f := by
  apply (flatSchemeHomEquiv H F X).injective
  change flatSchemeLift H F X (g ≫ f) ≫ FlatGroup.comparison H F =
    (g ≫ flatSchemeLift H F Y f) ≫ FlatGroup.comparison H F
  rw [flatSchemeLift_comp, Category.assoc, flatSchemeLift_comp]

/-- Exact comparison group laws on every flat scheme, without finite-type conditions. -/
def flatSchemePointsMulEquiv [IsDedekindDomain A]
    (X : Over (Base (A := A))) [Flat X.hom] :
    letI := FlatGroup.groupObject H F
    letI := LocalDensityMass.NaiveOrthogonal.groupObject H
    (X ⟶ Over.mk (flatClosureProjection H F)) ≃* (X ⟶ Over.mk (projection H)) := by
  letI := FlatGroup.groupObject H F
  letI := LocalDensityMass.NaiveOrthogonal.groupObject H
  exact
    { toEquiv := flatSchemeHomEquiv H F X
      map_mul' := by
        intro g h
        change (g * h) ≫ FlatGroup.comparison H F =
          (g ≫ FlatGroup.comparison H F) * (h ≫ FlatGroup.comparison H F)
        simpa only [FlatGroup.comparisonPointsHom_eq] using
          (FlatGroup.comparisonPointsHom H F X).map_mul g h }

namespace SmoothLiftInterface
variable {H} (G : SmoothLiftInterface H)

/-- Conditional model comparison factors into the closure, using only its smoothness. -/
def flatComparisonOver : Over.mk G.structureMap ⟶ Over.mk (flatClosureProjection H F) := by
  letI : Smooth (Over.mk G.structureMap).hom := G.smooth
  exact flatSchemeLift H F (Over.mk G.structureMap) G.comparisonOver

@[simp] theorem flatComparisonOver_comp :
    G.flatComparisonOver F ≫ FlatGroup.comparison H F = G.comparisonOver := by
  letI : Smooth (Over.mk G.structureMap).hom := G.smooth
  exact flatSchemeLift_comp H F _ _

/-- The same explicit eq2a formulation also gives the unique lift into the model from
closure maps. No model existence is added. -/
theorem existsUnique_flatLiftOver (X : SmoothTest (A := A))
    (f : X.obj ⟶ Over.mk (flatClosureProjection H F)) :
    ∃! g : X ⟶ G.testObject, g.hom ≫ G.flatComparisonOver F = f := by
  letI := X.property.1
  obtain ⟨g, hg, hu⟩ := G.existsUnique_liftOver X (f ≫ FlatGroup.comparison H F)
  refine ⟨g, ?_, ?_⟩
  · apply (flatSchemeHomEquiv H F X.obj).injective
    change (g.hom ≫ G.flatComparisonOver F) ≫ FlatGroup.comparison H F =
      f ≫ FlatGroup.comparison H F
    exact (Category.assoc g.hom (G.flatComparisonOver F) (FlatGroup.comparison H F)).trans
      ((congrArg (fun z => g.hom ≫ z) (G.flatComparisonOver_comp F)).trans hg)
  · intro k hk
    apply hu k
    exact (congrArg (fun z => k.hom ≫ z) (G.flatComparisonOver_comp F).symm).trans
      ((Category.assoc k.hom (G.flatComparisonOver F) (FlatGroup.comparison H F)).symm.trans
        (congrArg (fun z => z ≫ FlatGroup.comparison H F) hk))

/-- Conditional eq2a point groups compare with the closure on smooth finite-type tests. -/
def flatComparisonPointsMulEquiv [IsDedekindDomain A] (X : SmoothTest (A := A)) :
    letI := G.groupObject
    letI := FlatGroup.groupObject H F
    (X.obj ⟶ Over.mk G.structureMap) ≃* (X.obj ⟶ Over.mk (flatClosureProjection H F)) := by
  letI := X.property.1
  letI := G.groupObject
  letI := FlatGroup.groupObject H F
  letI := LocalDensityMass.NaiveOrthogonal.groupObject H
  exact (G.comparisonPointsMulEquiv X).trans (flatSchemePointsMulEquiv H F X.obj).symm

@[simp] theorem flatComparisonPointsMulEquiv_eq [IsDedekindDomain A]
    (X : SmoothTest (A := A)) (g : X.obj ⟶ Over.mk G.structureMap) :
    G.flatComparisonPointsMulEquiv F X g = g ≫ G.flatComparisonOver F := by
  letI := X.property.1
  letI := G.groupObject
  letI := FlatGroup.groupObject H F
  letI := LocalDensityMass.NaiveOrthogonal.groupObject H
  apply (flatSchemePointsMulEquiv H F X.obj).injective
  change (flatSchemePointsMulEquiv H F X.obj)
    ((flatSchemePointsMulEquiv H F X.obj).symm (G.comparisonPointsMulEquiv X g)) =
      (g ≫ G.flatComparisonOver F) ≫ FlatGroup.comparison H F
  rw [MulEquiv.apply_symm_apply, G.comparisonPointsMulEquiv_eq,
    Category.assoc, flatComparisonOver_comp]

open CartesianMonoidalCategory MonoidalCategory

/-- Group compatibility descends through the closed comparison, with no extra premise. -/
theorem flatComparison_isMonHom [IsDedekindDomain A] :
    letI := G.groupObject
    letI := FlatGroup.groupObject H F
    IsMonHom (G.flatComparisonOver F) := by
  letI := G.groupObject
  letI := FlatGroup.groupObject H F
  constructor
  · have h := (G.flatComparisonPointsMulEquiv F (𝟙_ (SmoothTest (A := A)))).map_one
    simp only [flatComparisonPointsMulEquiv_eq, Hom.one_def] at h
    change (toUnit (𝟙_ (Over (Base (A := A)))) ≫ η) ≫ G.flatComparisonOver F =
      toUnit (𝟙_ (Over (Base (A := A)))) ≫ η at h
    simpa only [toUnit_unit, Category.id_comp] using h
  · let p : (G.testObject ⊗ G.testObject).obj ⟶ Over.mk G.structureMap :=
      fst (Over.mk G.structureMap) (Over.mk G.structureMap)
    let q : (G.testObject ⊗ G.testObject).obj ⟶ Over.mk G.structureMap :=
      snd (Over.mk G.structureMap) (Over.mk G.structureMap)
    have h := (G.flatComparisonPointsMulEquiv F (G.testObject ⊗ G.testObject)).map_mul p q
    simp only [flatComparisonPointsMulEquiv_eq] at h
    change (fst (Over.mk G.structureMap) (Over.mk G.structureMap) *
        snd (Over.mk G.structureMap) (Over.mk G.structureMap)) ≫ G.flatComparisonOver F =
      (fst (Over.mk G.structureMap) (Over.mk G.structureMap) ≫ G.flatComparisonOver F) *
        (snd (Over.mk G.structureMap) (Over.mk G.structureMap) ≫ G.flatComparisonOver F) at h
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp,
      lift_fst_comp_snd_comp] using h

theorem flatComparison_inv [IsDedekindDomain A] :
    letI := G.groupObject
    letI := FlatGroup.groupObject H F
    GrpObj.inv ≫ G.flatComparisonOver F = G.flatComparisonOver F ≫ GrpObj.inv := by
  letI := G.groupObject
  letI := FlatGroup.groupObject H F
  letI := G.flatComparison_isMonHom F
  exact GrpObj.inv_hom (G.flatComparisonOver F)

end SmoothLiftInterface
end LocalDensityMass.NaiveOrthogonal


namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- Every conditional model lift agrees with the unconditional reflection family
in the closure. The same unsupplied eq2a formulation remains explicit. -/
theorem reflectionModelLift_flatComparison
    (G : NaiveOrthogonal.SmoothLiftInterface L.gram)
    (g : L.reflectionOpenScheme π i hπ ⟶ G.model)
    (hg : g ≫ G.comparison = L.reflectionNaiveMorphism π i hπ) :
    g ≫ (G.flatComparisonOver F).left = L.reflectionFlatClosureMorphism π i hπ := by
  letI := NaiveOrthogonal.flatClosureComparison_isClosedImmersion L.gram F
  apply (cancel_mono (NaiveOrthogonal.flatClosureComparison L.gram F)).mp
  have hc := congrArg (fun k => k.left) (G.flatComparisonOver_comp F)
  change (G.flatComparisonOver F).left ≫
    NaiveOrthogonal.flatClosureComparison L.gram F = G.comparison at hc
  rw [Category.assoc, hc, hg, L.reflectionFlatClosureMorphism_comp]

end LocalDensityMass.BasedLattice
