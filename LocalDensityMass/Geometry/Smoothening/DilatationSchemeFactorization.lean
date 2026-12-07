import LocalDensityMass.Geometry.Smoothening.AffineDilatationGeometry
import LocalDensityMass.Foundations.FlatDescent.FlatSchemeFactorization
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! General flat-scheme center gluing and the affine dilatation universal property.
Local equations are literal equations of structure-sheaf sections. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace LocalDensityMass.AffineDilatation
open LocalDensityMass.NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] [IsDomain A]
variable (X : Over (Base (A := A))) [Flat X.hom]
variable (π : A) (hπ : π ≠ 0)

/-- Every point has an open neighborhood on which the section is
multipliable by π. No quotient, compatible family or gluing is supplied. -/
def LocallyDivisible (s : globalRing X) : Prop :=
  ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ ∃ t : Γ(X.left, U),
    sectionScalarMap X U π * t =
      (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom s

include hπ in
/-- Flatness makes independently chosen local quotients agree on every overlap. -/
theorem existsUnique_globalDivision (s : globalRing X) (hs : LocallyDivisible X π s) :
    ∃! t : globalRing X, algebraMap A (globalRing X) π * t = s := by
  classical
  choose U hx t ht using hs
  have hc : (⊤ : X.left.Opens) ≤ iSup U := by
    intro x _
    exact (Opens.mem_iSup).mpr ⟨x, hx x⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.left.presheaf U t := by
    intro x y
    apply sectionScalarMap_mul_left_injective X (U x ⊓ U y) (IsRegular.of_ne_zero hπ)
    have hx := congrArg (X.left.presheaf.map (Opens.infLELeft (U x) (U y)).op).hom (ht x)
    have hy := congrArg (X.left.presheaf.map (Opens.infLERight (U x) (U y)).op).hom (ht y)
    simp only [Opens.infLELeft] at hx
    simp only [Opens.infLERight] at hy
    rw [map_mul, sectionScalarMap_restrict (U := U x) (V := U x ⊓ U y) X inf_le_left π,
      sectionRestriction_comp (U := ⊤) (V := U x) (W := U x ⊓ U y) X inf_le_left le_top] at hx
    rw [map_mul, sectionScalarMap_restrict (U := U y) (V := U x ⊓ U y) X inf_le_right π,
      sectionRestriction_comp (U := ⊤) (V := U y) (W := U x ⊓ U y) X inf_le_right le_top] at hy
    exact hx.trans hy.symm
  obtain ⟨gl₀, hgl₀, _⟩ := X.left.sheaf.existsUnique_gluing' U ⊤
    (fun x => homOfLE (show U x ≤ ⊤ from le_top)) hc t hcompat
  let gl : globalRing X := gl₀
  have hgl : ∀ x, (X.left.presheaf.map (homOfLE (show U x ≤ ⊤ from le_top)).op).hom gl = t x := hgl₀
  have hmul : algebraMap A (globalRing X) π * gl = s := by
    apply X.left.IsSheaf.section_ext fun x _ => ?_
    refine ⟨U x, le_top, hx x, ?_⟩
    change (X.left.presheaf.map (homOfLE (show U x ≤ ⊤ from le_top)).op).hom
      (algebraMap A (globalRing X) π * gl) = _
    rw [map_mul]
    change sectionScalarMap X (U x) π * _ = _
    rw [hgl x]
    exact ht x
  refine ⟨gl, hmul, ?_⟩
  intro t' ht'
  letI := globalRing_isTorsionFree X
  apply (smul_right_injective (globalRing X) hπ)
  simpa only [Algebra.smul_def] using ht'.trans hmul.symm

include hπ in
/-- The local special-fiber condition is exactly global divisibility. -/
theorem locallyDivisible_iff (s : globalRing X) :
    LocallyDivisible X π s ↔ algebraMap A (globalRing X) π ∣ s := by
  constructor
  · intro hs
    obtain ⟨t, ht, _⟩ := existsUnique_globalDivision X π hπ s hs
    exact ⟨t, ht.symm⟩
  · rintro ⟨t, ht⟩ x
    refine ⟨⊤, trivial, t, ?_⟩
    simpa [sectionScalarMap] using ht.symm

variable (R : Type u) [CommRing R] [Algebra A R]
variable {σ : Type u} (g : σ → R)

/-- Local reduction kills every generator of the closed center. Each
neighborhood uses the structure sheaf and the quotient by π. -/
def LocalCenterCondition (f : R →ₐ[A] globalRing X) : Prop :=
  ∀ j : σ, ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧
    Ideal.Quotient.mk (Ideal.span ({sectionScalarMap X U π} : Set Γ(X.left, U)))
      ((X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom (f (g j))) = 0

include hπ in
/-- Quotient annihilation gives local divisions, whose compatibility and
existence are derived by the previous gluing theorem. -/
theorem localCenterCondition_iff (f : R →ₐ[A] globalRing X) :
    LocalCenterCondition X π R g f ↔ CenterCondition A R π g f := by
  constructor
  · intro hf j
    apply (locallyDivisible_iff X π hπ (f (g j))).mp
    intro x
    obtain ⟨U, hx, hU⟩ := hf j x
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hU)
    exact ⟨U, hx, t, ht.symm⟩
  · intro hf j _
    refine ⟨⊤, trivial, Ideal.Quotient.eq_zero_iff_mem.mpr ?_⟩
    apply Ideal.mem_span_singleton.mpr
    simpa [sectionScalarMap] using (hf j)

variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- The dilatation comparison in schemes over the given base. -/
def comparisonOver : Over.mk (projection A F R π g) ⟶
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))) :=
  Over.homMk (morphism A F R π g) (morphism_over A F R π g)

omit [IsDomain A] [Flat X.hom] [IsFractionRing A F] in
/-- Literal coordinate composition on every scheme, not just affine tests. -/
theorem comparisonOver_coordinates (f : X ⟶ Over.mk (projection A F R π g)) :
    affineOverHomEquiv R X (f ≫ comparisonOver π R g F) =
      (affineOverHomEquiv (Ring A F R π g) X f).comp (comparison A F R π g) := by
  apply AlgHom.ext
  intro r
  exact congrArg (fun φ : CommRingCat.of R ⟶ globalRing X => φ r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of R)
      (CommRingCat.of (Ring A F R π g)) f.left
      (CommRingCat.ofHom (comparison A F R π g).toRingHom))

/-- Local center annihilation constructs a morphism on every flat
scheme. No local-compatible-family or global-division certificate is supplied. -/
def flatSchemeLift (f : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    (hf : LocalCenterCondition X π R g (affineOverHomEquiv R X f)) :
    X ⟶ Over.mk (projection A F R π g) := by
  letI := globalRing_isTorsionFree X
  exact (affineOverHomEquiv (Ring A F R π g) X).symm
    (lift A F R π g (affineOverHomEquiv R X f)
      ((localCenterCondition_iff X π hπ R g _).mp hf))

@[simp] theorem flatSchemeLift_comp
    (f : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    (hf : LocalCenterCondition X π R g (affineOverHomEquiv R X f)) :
    flatSchemeLift X π hπ R g F f hf ≫ comparisonOver π R g F = f := by
  letI := globalRing_isTorsionFree X
  apply (affineOverHomEquiv R X).injective
  rw [comparisonOver_coordinates]
  change ((affineOverHomEquiv (Ring A F R π g) X)
    ((affineOverHomEquiv (Ring A F R π g) X).symm _)).comp _ = _
  rw [Equiv.apply_symm_apply, lift_comparison]

omit [IsFractionRing A F] in
include hπ in
/-- Uniqueness uses flat-section regularity, rather than assuming the
comparison is a monomorphism on arbitrary nonflat schemes. -/
theorem flatScheme_hom_ext (f h : X ⟶ Over.mk (projection A F R π g))
    (he : f ≫ comparisonOver π R g F = h ≫ comparisonOver π R g F) : f = h := by
  letI := globalRing_isTorsionFree X
  apply (affineOverHomEquiv (Ring A F R π g) X).injective
  apply hom_ext A F R π g hπ
  have h := congrArg (affineOverHomEquiv R X) he
  rwa [comparisonOver_coordinates, comparisonOver_coordinates] at h

include hπ in
/-- General flat-scheme unique factorization with literal local center condition. -/
theorem existsUnique_flatSchemeLift
    (f : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    (hf : LocalCenterCondition X π R g (affineOverHomEquiv R X f)) :
    ∃! h : X ⟶ Over.mk (projection A F R π g), h ≫ comparisonOver π R g F = f :=
  ⟨flatSchemeLift X π hπ R g F f hf, flatSchemeLift_comp X π hπ R g F f hf,
    fun h hh => flatScheme_hom_ext X π hπ R g F h _
      (hh.trans (flatSchemeLift_comp X π hπ R g F f hf).symm)⟩

omit [IsFractionRing A F] in
include hπ in
/-- Every scheme factor has exactly the literal local center property. -/
theorem localCenterCondition_of_factor (f : X ⟶ Over.mk (projection A F R π g)) :
    LocalCenterCondition X π R g
      (affineOverHomEquiv R X (f ≫ comparisonOver π R g F)) := by
  rw [comparisonOver_coordinates]
  apply (localCenterCondition_iff X π hπ R g _).mpr
  exact centerCondition_of_factor A F R π g _

/-- Exact point representation on all flat schemes satisfying the local
special-fiber condition, including empty and nonaffine schemes. -/
def flatSchemeHomEquiv : (X ⟶ Over.mk (projection A F R π g)) ≃
    {f : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))) //
      LocalCenterCondition X π R g (affineOverHomEquiv R X f)} where
  toFun f := ⟨f ≫ comparisonOver π R g F,
    localCenterCondition_of_factor X π hπ R g F f⟩
  invFun f := flatSchemeLift X π hπ R g F f.val f.property
  left_inv _ := flatScheme_hom_ext X π hπ R g F _ _ (flatSchemeLift_comp X π hπ R g F _ _)
  right_inv f := Subtype.ext (flatSchemeLift_comp X π hπ R g F f.val f.property)

include hπ in
/-- The local center property pulls back along every map between flat schemes;
the map itself is not required to be flat. -/
theorem localCenterCondition_pullback {Y : Over (Base (A := A))} [Flat Y.hom]
    (q : X ⟶ Y)
    (f : Y ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    (hf : LocalCenterCondition Y π R g (affineOverHomEquiv R Y f)) :
    LocalCenterCondition X π R g (affineOverHomEquiv R X (q ≫ f)) := by
  apply (localCenterCondition_iff X π hπ R g _).mpr
  rw [affineOverHomEquiv_comp]
  exact centerCondition_map A R π g _
    ((localCenterCondition_iff Y π hπ R g _).mp hf) (globalPullback q)

/-- General flat-scheme factorization is natural in the scheme test. -/
theorem flatSchemeLift_natural {Y : Over (Base (A := A))} [Flat Y.hom]
    (q : X ⟶ Y)
    (f : Y ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    (hf : LocalCenterCondition Y π R g (affineOverHomEquiv R Y f)) :
    flatSchemeLift X π hπ R g F (q ≫ f)
      (localCenterCondition_pullback X π hπ R g q f hf) =
        q ≫ flatSchemeLift Y π hπ R g F f hf := by
  apply flatScheme_hom_ext X π hπ R g F
  rw [flatSchemeLift_comp, Category.assoc, flatSchemeLift_comp]

include hπ in
/-- Ordinary scheme morphisms have the same unique factorization. The over-A
structure equation of the factor is derived from its comparison equation. -/
theorem existsUnique_flatSchemeFactorization {S : Scheme.{u}}
    (s : S ⟶ Base (A := A)) [Flat s] (f : S ⟶ Spec (CommRingCat.of R))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)) = s)
    (hc : LocalCenterCondition (Over.mk s) π R g
      (affineOverHomEquiv R (Over.mk s) (Over.homMk f hf))) :
    ∃! h : S ⟶ scheme A F R π g, h ≫ morphism A F R π g = f := by
  letI : Flat (Over.mk s).hom := inferInstanceAs (Flat s)
  obtain ⟨h, hh, hu⟩ := existsUnique_flatSchemeLift (Over.mk s) π hπ R g F (Over.homMk f hf) hc
  refine ⟨h.left, congrArg (fun k => k.left) hh, ?_⟩
  intro k hk
  have hks : k ≫ projection A F R π g = s := by
    rw [← morphism_over A F R π g, ← Category.assoc, hk, hf]
  have he := hu (Over.homMk k hks) (by apply Over.OverMorphism.ext; exact hk)
  exact congrArg (fun k => k.left) he

end LocalDensityMass.AffineDilatation
