import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsCore
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian

/-! Generic coset/clopen image core, separated from the identity-factor tail.
Public declarations remain; group and finite-presentation adapters
avoid using the earlier source-phi-surjectivity chain as an input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ConnectedOpenGroupImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

/-- Group right-translation on unit-scheme points. -/
private theorem mulRight_point {K : Type u} [Field K]
    {H : Over (NaiveOrthogonal.Base (A := K))} [GrpObj H]
    (p q : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H) :
    p ≫ (GrpObj.mulRight q).hom = p * q := by
  simp only [GrpObj.mulRight_hom, comp_lift_assoc, Category.comp_id,
    comp_toUnit_assoc, toUnit_unit, Category.id_comp, Hom.mul_def]

variable {k : Type u} [Field k] [IsAlgClosed k]
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra.FiniteType k R] [Algebra.FiniteType k S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  (f : affine (A := k) S ⟶ affine (A := k) R) [IsMonHom f]
abbrev Points (B : Type u) [CommRing B] [Algebra k B] := 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) B
def point (ε : R →ₐ[k] k) : Points (k := k) R := (baseIso (k := k)).inv ≫ affineMap ε
local instance imageIsAffine : IsAffine (affine (A := k) S).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of S)))
local instance targetAffine : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))

def setoid : Setoid (Points (k := k) R) where
  r x y := ∃ g : Points (k := k) S, (g ≫ f)*x = y
  iseqv := ⟨fun x => ⟨1,by rw [MonObj.one_comp,one_mul]⟩, fun {x y} h => by
    obtain ⟨g,rfl⟩ := h
    refine ⟨g⁻¹,?_⟩
    change (GroupSchemeKernel.pointHom f (𝟙_ (Over (NaiveOrthogonal.Base (A := k))))) (g⁻¹) *
      ((GroupSchemeKernel.pointHom f (𝟙_ (Over (NaiveOrthogonal.Base (A := k))))) g * x) = x
    rw [map_inv,inv_mul_cancel_left], fun {x y z} hxy hyz => by
    obtain ⟨g,rfl⟩ := hxy
    obtain ⟨h,rfl⟩ := hyz
    exact ⟨h*g,by rw [MonObj.mul_comp,mul_assoc]⟩⟩
def pointClass (x : Points (k := k) R) := Quotient.mk (setoid R S f) x

def image (x : Points (k := k) R) : Set (PrimeSpectrum R) :=
  Set.range (f ≫ (GrpObj.mulRight x).hom).left

omit [Algebra.FiniteType k R] in
/-- Entire image membership at a geometric point gives a whole
point lift, including all coordinates. -/
theorem image_iff_class (x : Points (k := k) R) (ε : R →ₐ[k] k) :
    GeometricImagePoint.prime ε ∈ image R S f x ↔
      pointClass R S f x = pointClass R S f (point R ε) := by
  rw [show pointClass R S f x = pointClass R S f (point R ε) ↔
      ∃ g : Points (k := k) S, (g ≫ f)*x = point R ε from Quotient.eq]
  rw [image,← affineMap_coordinates R (f ≫ (GrpObj.mulRight x).hom)]
  change GeometricImagePoint.prime ε ∈ Set.range
    (PrimeSpectrum.comap (coordinates R (f ≫ (GrpObj.mulRight x).hom)).toRingHom) ↔ _
  rw [GeometricImagePoint.image_iff_lift]
  constructor
  · rintro ⟨ψ,hψ⟩
    refine ⟨point S ψ,?_⟩
    rw [← mulRight_point,Category.assoc]
    dsimp only [point]
    rw [Category.assoc,← affineMap_coordinates R (f ≫ (GrpObj.mulRight x).hom),← affineMap_comp,hψ]
  · rintro ⟨g,hg⟩
    refine ⟨coordinates S ((baseIso (k := k)).hom ≫ g),?_⟩
    have he : ((baseIso (k := k)).hom ≫ g) ≫ (f ≫ (GrpObj.mulRight x).hom) = affineMap ε := by
      rw [Category.assoc,← Category.assoc g,mulRight_point,hg]
      dsimp only [point]
      rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
    have h := congrArg (coordinates R) he
    rw [← affineMap_coordinates S ((baseIso (k := k)).hom ≫ g),coordinates_comp,coordinates_affineMap] at h
    exact h

local instance imageLocallyOfFiniteType : LocallyOfFiniteType (affine (A := k) S).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance targetFT : LocallyOfFiniteType (affine (A := k) R).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
variable [Flat f.left]
local instance imageMapFP : LocallyOfFinitePresentation f.left := by
  haveI : LocallyOfFiniteType (f.left ≫ (affine (A := k) R).hom) := by
    rw [f.w]
    infer_instance
  letI : LocallyOfFiniteType f.left :=
    locallyOfFiniteType_of_comp f.left (affine (A := k) R).hom
  letI : IsLocallyNoetherian (affine (A := k) R).left :=
    @LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of k))
      (affine (A := k) R).hom inferInstance inferInstance
  letI : IsNoetherianRing Γ((affine (A := k) R).left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have ht : f.left.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  apply (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mpr
  algebraize [f.left.appTop.hom]
  exact (Algebra.FinitePresentation.of_finiteType
    (R := Γ((affine (A := k) R).left, ⊤))
    (A := Γ((affine (A := k) S).left, ⊤))).mp ht

omit [IsAlgClosed k] [GrpObj (affine (A := k) S)] [IsMonHom f] in
theorem image_open (x : Points (k := k) R) : IsOpen (image R S f x) := by
  letI : Flat (f ≫ (GrpObj.mulRight x).hom).left := by change Flat (_ ≫ _); infer_instance
  letI : LocallyOfFinitePresentation (f ≫ (GrpObj.mulRight x).hom).left := by
    change LocallyOfFinitePresentation (_ ≫ _); infer_instance
  exact (f ≫ (GrpObj.mulRight x).hom).left.isOpenMap.isOpen_range

theorem image_eq_of_class {x y : Points (k := k) R}
    (hxy : pointClass R S f x = pointClass R S f y) : image R S f x = image R S f y := by
  apply GeometricImagePoint.open_ext (K := k) (image_open R S f x) (image_open R S f y)
  intro ε
  rw [image_iff_class,image_iff_class,hxy]

theorem image_disjoint {x y : Points (k := k) R}
    (hxy : pointClass R S f x ≠ pointClass R S f y) : Disjoint (image R S f x) (image R S f y) := by
  rw [Set.disjoint_iff_inter_eq_empty,← Set.not_nonempty_iff_eq_empty]
  intro h
  obtain ⟨ε,hx,hy⟩ := GeometricImagePoint.point_in_locallyClosed (K := k) h
    ((image_open R S f x).inter (image_open R S f y)).isLocallyClosed
  exact hxy (((image_iff_class R S f x ε).mp hx).trans
    ((image_iff_class R S f y ε).mp hy).symm)

theorem image_cover : (⋃ x : Points (k := k) R, image R S f x) = Set.univ := by
  apply GeometricImagePoint.open_ext (K := k) (isOpen_iUnion (image_open R S f)) isOpen_univ
  intro ε
  constructor
  · intro _; trivial
  · intro _
    exact Set.mem_iUnion.mpr ⟨point R ε,(image_iff_class R S f _ ε).mpr rfl⟩

theorem image_compl (x : Points (k := k) R) :
    (image R S f x)ᶜ = ⋃ (y : Points (k := k) R) (_ : pointClass R S f y ≠ pointClass R S f x),
      image R S f y := by
  ext q
  constructor
  · intro hq
    have hc : q ∈ ⋃ y : Points (k := k) R, image R S f y := by rw [image_cover]; trivial
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hc
    have hn : pointClass R S f y ≠ pointClass R S f x := by
      intro he; rw [image_eq_of_class R S f he] at hy; exact hq hy
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hn,hy⟩⟩
  · intro hq
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hn,hy⟩ := Set.mem_iUnion.mp hy
    exact fun hx => Set.disjoint_left.mp (image_disjoint R S f hn) hy hx

theorem image_clopen (x : Points (k := k) R) : IsClopen (image R S f x) := by
  refine ⟨?_,image_open R S f x⟩
  have hc : IsOpen (image R S f x)ᶜ := by
    rw [image_compl]; exact isOpen_iUnion (fun y => isOpen_iUnion (fun _ => image_open R S f y))
  simpa only [compl_compl] using hc.isClosed_compl

/-- Connectedness forces the whole open group image to be all primes.
No arbitrary-algebra point-surjectivity assertion is made. -/
theorem surjective [ConnectedSpace (PrimeSpectrum R)] : Surjective f.left := by
  have he : image R S f 1 = Set.univ := (image_clopen R S f 1).eq_univ
    ⟨GeometricImagePoint.prime (coordinates R ((baseIso (k := k)).hom ≫ (1 : Points (k := k) R))),
      (image_iff_class R S f 1 _).mpr (by dsimp only [point]; rw [affineMap_coordinates,← Category.assoc,Iso.inv_hom_id,Category.id_comp])⟩
  have hf : f ≫ (GrpObj.mulRight (1 : Points (k := k) R)).hom = f := by
    simp only [Hom.one_def,CartesianMonoidalCategory.toUnit_unit,Category.id_comp,GrpObj.mulRight_one,Iso.refl_hom,Category.comp_id]
  rw [image,hf] at he
  exact ⟨Set.range_eq_univ.mp he⟩
end LocalDensityMass.ConnectedOpenGroupImage
