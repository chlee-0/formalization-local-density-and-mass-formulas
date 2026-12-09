import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalCoordinates
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleGroupQuotient
import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentModel
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisMorphismCore

/-! Finite-etale universal factors through the same invariant
component target. Geometric factors and invariant preimages are proved internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- The tensor coordinates inherit the geometric universal
property via the true fibre iso and its whole triangle. -/
theorem tensorCoordinates_existsUnique_factor {T : Type u} [CommRing T] [Algebra K T]
    [Module.Finite K T] [Algebra.Etale K T]
    (φ : T →ₐ[K] K ⊗[k] NaiveOrthogonal.globalRing E) :
    ∃! ψ : T →ₐ[K] (Labels (K := K) E → K), (tensorCoordinates E).comp ψ = φ := by
  obtain ⟨g,hg,_⟩ := GeometricComponentModel.scheme_existsUnique_factor (fibre (K := K) E)
    ((tensorIso E).hom ≫ AffineEtaleReduction.affineMap φ)
  let ψ := AffineEtaleReduction.coordinates T g
  have hs : AffineEtaleReduction.affineMap ((tensorCoordinates E).comp ψ) =
      AffineEtaleReduction.affineMap φ := by
    rw [AffineEtaleReduction.affineMap_comp]
    apply (cancel_epi (tensorIso E).hom).mp
    rw [← Category.assoc,tensorProjection_triangle,
      AffineEtaleReduction.affineMap_coordinates]
    exact hg
  have hψ : (tensorCoordinates E).comp ψ = φ :=
    (AffineEtaleReduction.coordinatesEquiv T).symm.injective hs
  refine ⟨ψ,hψ,?_⟩
  intro χ hχ
  apply AlgHom.ext
  intro t
  exact tensorCoordinates_injective E
    ((AlgHom.congr_fun hχ t).trans (AlgHom.congr_fun hψ t).symm)

/-- Every geometric component preimage of a Gamma coordinate is
actually invariant, by the entire semilinear square. -/
theorem coordinate_preimage_of_geometric (s : NaiveOrthogonal.globalRing E)
    (f : Labels (K := K) E → K)
    (hf : tensorCoordinates E f = Algebra.TensorProduct.includeRight s) :
    ∃ b : invariantAlgebra (K := K) E, descendedCoordinates (K := K) E b = s := by
  have hfixed : f ∈ invariantAlgebra (K := K) E := by
    intro σ
    apply tensorCoordinates_injective E
    change tensorCoordinates E (functionRepresentation E σ f) = tensorCoordinates E f
    rw [← tensorCoordinates_scalar,hf,TensorFixedScalar.includeRight_fixed]
  refine ⟨⟨f,hfixed⟩,?_⟩
  apply TensorFixedScalar.includeRight_injective (k := k) (K := K)
  rw [descendedCoordinates_include]
  exact hf

/-- Every coefficient of every finite-etale base-field map has
an invariant coordinate preimage. No factor or descent certificate is supplied. -/
theorem finiteEtale_coefficient_preimage (T : Type u) [CommRing T] [Algebra k T]
    [Module.Finite k T] [Algebra.Etale k T]
    (φ : T →ₐ[k] NaiveOrthogonal.globalRing E) (t : T) :
    ∃ b : invariantAlgebra (K := K) E, descendedCoordinates (K := K) E b = φ t := by
  let Φ : K ⊗[k] T →ₐ[K] K ⊗[k] NaiveOrthogonal.globalRing E :=
    Algebra.TensorProduct.map (AlgHom.id K K) φ
  obtain ⟨ψ,hψ,_⟩ := tensorCoordinates_existsUnique_factor E Φ
  apply coordinate_preimage_of_geometric E (φ t) (ψ (1 ⊗ₜ[k] t))
  have h := AlgHom.congr_fun hψ (1 ⊗ₜ[k] t)
  simpa only [AlgHom.comp_apply,Φ,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
    Algebra.TensorProduct.includeRight_apply] using h

/-- Whole base-field factor through the same invariant algebra. -/
def finiteEtaleFactor (T : Type u) [CommRing T] [Algebra k T]
    [Module.Finite k T] [Algebra.Etale k T]
    (φ : T →ₐ[k] NaiveOrthogonal.globalRing E) : T →ₐ[k] invariantAlgebra (K := K) E :=
  ComponentProductScalar.liftThrough (descendedCoordinates (K := K) E)
    (descendedCoordinates_injective (K := K) E) φ (finiteEtale_coefficient_preimage (K := K) E T φ)

/-- The factor preserves the entire coordinate map. -/
theorem finiteEtaleFactor_comp (T : Type u) [CommRing T] [Algebra k T]
    [Module.Finite k T] [Algebra.Etale k T]
    (φ : T →ₐ[k] NaiveOrthogonal.globalRing E) :
    (descendedCoordinates (K := K) E).comp (finiteEtaleFactor (K := K) E T φ) = φ := by
  apply AlgHom.ext
  intro t
  exact ComponentProductScalar.liftThrough_apply (descendedCoordinates (K := K) E)
    (descendedCoordinates_injective (K := K) E) φ
    (finiteEtale_coefficient_preimage (K := K) E T φ) t

/-- Unique factor for every finite-etale base-field algebra target. -/
theorem finiteEtale_existsUnique_factor (T : Type u) [CommRing T] [Algebra k T]
    [Module.Finite k T] [Algebra.Etale k T]
    (φ : T →ₐ[k] NaiveOrthogonal.globalRing E) :
    ∃! ψ : T →ₐ[k] invariantAlgebra (K := K) E,
      (descendedCoordinates (K := K) E).comp ψ = φ := by
  refine ⟨finiteEtaleFactor (K := K) E T φ,finiteEtaleFactor_comp (K := K) E T φ,?_⟩
  intro ψ hψ
  apply AlgHom.ext
  intro t
  exact descendedCoordinates_injective (K := K) E
    ((AlgHom.congr_fun hψ t).trans (AlgHom.congr_fun (finiteEtaleFactor_comp (K := K) E T φ) t).symm)

/-- The base-field projection represents all maps to
finite-etale affine schemes, including the full nonreduced source. -/
theorem affine_existsUnique_factor {T : Type u} [CommRing T] [Algebra k T]
    [Module.Finite k T] [Algebra.Etale k T]
    (f : E ⟶ AffineEtaleReduction.affine (A := k) T) :
    ∃! g : invariantScheme (K := K) E ⟶ AffineEtaleReduction.affine (A := k) T,
      componentProjection (K := K) E ≫ g = f := by
  let e := ComponentAffine.globalIso E
  obtain ⟨ψ,hψ,huniq⟩ := finiteEtale_existsUnique_factor (K := K) E T
    (AffineEtaleReduction.coordinates T (e.inv ≫ f))
  have hs : componentProjection (K := K) E ≫ AffineEtaleReduction.affineMap ψ = f := by
    change (e.hom ≫ AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E)) ≫ _ = _
    rw [Category.assoc,← AffineEtaleReduction.affineMap_comp,hψ,
      AffineEtaleReduction.affineMap_coordinates,Iso.hom_inv_id_assoc]
  refine ⟨AffineEtaleReduction.affineMap ψ,hs,?_⟩
  intro g hg
  let π : E ⟶ AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E) := componentProjection E
  have he : e.inv ≫ π = AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E) := by
    change e.inv ≫ (e.hom ≫ AffineEtaleReduction.affineMap _) = _
    exact e.inv_hom_id_assoc _
  have hmaps : AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E) ≫ g = e.inv ≫ f :=
    (congrArg (fun z => z ≫ g) he.symm).trans
      ((Category.assoc e.inv π g).trans (congrArg (fun z => e.inv ≫ z) hg))
  have hc' : (descendedCoordinates (K := K) E).comp (AffineEtaleReduction.coordinates T g) =
      AffineEtaleReduction.coordinates T (e.inv ≫ f) :=
    (AffineEtaleReduction.coordinates_comp T _ g).symm.trans
      (congrArg (AffineEtaleReduction.coordinates T) hmaps)
  rw [← AffineEtaleReduction.affineMap_coordinates T g,huniq _ hc']

/-- Genuine finite target geometry derives its whole global algebra and
hence the universal factor, without receiving an affine model. -/
theorem scheme_existsUnique_factor (H : Over (NaiveOrthogonal.Base (A := k))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of k)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (f : E ⟶ H) :
    ∃! g : invariantScheme (K := K) E ⟶ H, componentProjection (K := K) E ≫ g = f := by
  letI : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
  letI : Module.Finite k (NaiveOrthogonal.globalRing H) := ComponentAffine.finiteScheme_globalFinite H
  letI : Algebra.Etale k (NaiveOrthogonal.globalRing H) := ComponentAffine.scheme_globalEtale H hH
  let e := ComponentAffine.globalIso H
  obtain ⟨g,hg,hu⟩ := affine_existsUnique_factor (K := K) E (f ≫ e.hom)
  refine ⟨g ≫ e.inv,?_,?_⟩
  · change componentProjection (K := K) E ≫ (g ≫ e.inv) = f
    rw [← Category.assoc,hg,Category.assoc,e.hom_inv_id,Category.comp_id]
  · intro a ha
    have hh : componentProjection (K := K) E ≫ (a ≫ e.hom) = f ≫ e.hom := by
      rw [← Category.assoc,ha]
    rw [← hu _ hh,Category.assoc,e.hom_inv_id,Category.comp_id]

/-- Representing Hom equivalence for the finite-etale quotient, with
forward map literally precomposition by the same projection. -/
def schemeHomEquiv (H : Over (NaiveOrthogonal.Base (A := k))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of k)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale) :
    (invariantScheme (K := K) E ⟶ H) ≃ (E ⟶ H) :=
  Equiv.ofBijective (fun g => componentProjection (K := K) E ≫ g) ⟨by
    intro f g h
    obtain ⟨a,_,hu⟩ := scheme_existsUnique_factor (K := K) E H hH
      (componentProjection (K := K) E ≫ f)
    exact (hu f rfl).trans (hu g h.symm).symm,by
    intro f
    obtain ⟨g,hg,_⟩ := scheme_existsUnique_factor (K := K) E H hH f
    exact ⟨g,hg⟩⟩

/-- The representing Hom equivalence preserves every target postcomposition;
there is no scheme-test affineness or group condition on that map. -/
theorem schemeHomEquiv_natural
    (H J : Over (NaiveOrthogonal.Base (A := k))) [IsFinite H.hom] [IsFinite J.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of k)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (hJ : ∀ {U : (Spec (CommRingCat.of k)).Opens} (_ : IsAffineOpen U)
      {V : J.left.Opens} (_ : IsAffineOpen V) (e : V ≤ J.hom ⁻¹ᵁ U),
      (J.hom.appLE U V e).hom.Etale)
    (a : H ⟶ J) (g : invariantScheme (K := K) E ⟶ H) :
    schemeHomEquiv (K := K) E J hJ (g ≫ a) = schemeHomEquiv (K := K) E H hH g ≫ a := by
  change componentProjection (K := K) E ≫ (g ≫ a) = (componentProjection (K := K) E ≫ g) ≫ a
  exact (Category.assoc _ _ _).symm

local instance universalTargetGroup : GrpObj (AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)) := targetGroup (K := K) E

/-- Full coordinate and tensor injection reflect the group laws of every
affine factor of a group map. -/
theorem affine_factor_isMonHom {T : Type u} [CommRing T] [Algebra k T]
    [GrpObj (AffineEtaleReduction.affine (A := k) T)]
    (f : E ⟶ AffineEtaleReduction.affine (A := k) T) [IsMonHom f]
    (g : invariantScheme (K := K) E ⟶ AffineEtaleReduction.affine (A := k) T)
    (hg : componentProjection (K := K) E ≫ g = f) :
    letI := targetGroup (K := K) E
    IsMonHom g := by
  letI := targetGroup (K := K) E
  let π : E ⟶ AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E) := componentProjection E
  let g' : AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E) ⟶
      AffineEtaleReduction.affine (A := k) T := g
  have hg' : π ≫ g' = f := hg
  let e := ComponentAffine.globalIso E
  letI := GrpObj.ofIso e
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := inferInstance
  letI : IsMonHom π := componentProjection_isMonHom (K := K) E
  have he : e.inv ≫ π = AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E) := by
    change e.inv ≫ (e.hom ≫ AffineEtaleReduction.affineMap _) = _
    exact e.inv_hom_id_assoc _
  letI : IsMonHom (AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E)) :=
    he ▸ (inferInstanceAs (IsMonHom (e.inv ≫ π)))
  let ψ := AffineEtaleReduction.coordinates T g'
  let φ := AffineEtaleReduction.coordinates T (e.inv ≫ f)
  have hφ : IsMonHom (AffineEtaleReduction.affineMap φ) :=
    (AffineEtaleReduction.affineMap_coordinates T (e.inv ≫ f)).symm ▸
      (inferInstanceAs (IsMonHom (e.inv ≫ f)))
  letI := hφ
  have hmaps : AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E) ≫ g' = e.inv ≫ f :=
    (congrArg (fun z => z ≫ g') he.symm).trans
      ((Category.assoc e.inv π g').trans (congrArg (fun z => e.inv ≫ z) hg'))
  have hc : (descendedCoordinates (K := K) E).comp ψ = φ :=
    (AffineEtaleReduction.coordinates_comp T _ g').symm.trans
      (congrArg (AffineEtaleReduction.coordinates T) hmaps)
  have h := ComponentAffine.factor_isMonHom (descendedCoordinates (K := K) E)
    (descendedCoordinates_injective (K := K) E) ψ φ hc
  have h' : IsMonHom g' := (AffineEtaleReduction.affineMap_coordinates T g') ▸ h
  exact h'

/-- Every finite-etale affine group target has a unique group factor. -/
theorem affine_group_existsUnique_factor {T : Type u} [CommRing T] [Algebra k T]
    [Module.Finite k T] [Algebra.Etale k T]
    [GrpObj (AffineEtaleReduction.affine (A := k) T)]
    (f : E ⟶ AffineEtaleReduction.affine (A := k) T) [IsMonHom f] :
    letI := targetGroup (K := K) E
    ∃! g : invariantScheme (K := K) E ⟶ AffineEtaleReduction.affine (A := k) T,
      componentProjection (K := K) E ≫ g = f ∧ IsMonHom g := by
  letI := targetGroup (K := K) E
  obtain ⟨g,hg,hu⟩ := affine_existsUnique_factor (K := K) E f
  exact ⟨g,⟨hg,affine_factor_isMonHom E f g hg⟩,fun a ha => hu a ha.1⟩

/-- Universal finite-etale GROUP scheme factor with no affine/model certificate.
Geometric etaleness is the exact defining condition on all affine-open maps. -/
theorem scheme_group_existsUnique_factor (H : Over (NaiveOrthogonal.Base (A := k)))
    [IsFinite H.hom] [GrpObj H]
    (hH : ∀ {U : (Spec (CommRingCat.of k)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (f : E ⟶ H) [IsMonHom f] :
    letI := targetGroup (K := K) E
    ∃! g : invariantScheme (K := K) E ⟶ H,
      componentProjection (K := K) E ≫ g = f ∧ IsMonHom g := by
  letI := targetGroup (K := K) E
  letI : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
  letI : Module.Finite k (NaiveOrthogonal.globalRing H) := ComponentAffine.finiteScheme_globalFinite H
  letI : Algebra.Etale k (NaiveOrthogonal.globalRing H) := ComponentAffine.scheme_globalEtale H hH
  let e := ComponentAffine.globalIso H
  letI := GrpObj.ofIso e
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := inferInstance
  obtain ⟨g,hg,hu⟩ := affine_group_existsUnique_factor (K := K) E (f ≫ e.hom)
  letI : IsMonHom g := hg.2
  refine ⟨g ≫ e.inv,⟨?_,inferInstance⟩,?_⟩
  · rw [← Category.assoc,hg.1,Category.assoc,e.hom_inv_id,Category.comp_id]
  · intro a ha
    letI : IsMonHom a := ha.2
    have hh : componentProjection (K := K) E ≫ (a ≫ e.hom) = f ≫ e.hom := by
      rw [← Category.assoc,ha.1]
    rw [← hu _ ⟨hh,inferInstance⟩,Category.assoc,e.hom_inv_id,Category.comp_id]

end LocalDensityMass.ComponentGalois
