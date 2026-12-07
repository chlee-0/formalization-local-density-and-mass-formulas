import LocalDensityMass.Foundations.Representations.LeadingActionDescent
import LocalDensityMass.Foundations.FlatDescent.AffineGroupQuotientDescent
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonalGroup

/-! The image units and the scalar action on the same Ga.
Whole equivariance uses the product cover, without test-point lifts. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
universe u
namespace LocalDensityMass.UnitCharacterImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance linearScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))

/-- Both range coordinates form an unit, with no reduced replacement. -/
def coordinateUnit (i : Fin N) : (algebra G χ)ˣ where
  val := generator G χ (i,false)
  inv := generator G χ (i,true)
  val_inv := by
    apply Subtype.val_injective
    exact (RepresentationProjectiveCharts.scalarUnitEquiv G (χ i)).val_inv
  inv_val := by
    apply Subtype.val_injective
    exact (RepresentationProjectiveCharts.scalarUnitEquiv G (χ i)).inv_val

/-- The regular character candidate is defined from those same coordinate units. -/
def coordinateCharacter (i : Fin N) : affine (A := k) (algebra G χ) ⟶ Unitriangular.glObject k 1 :=
  (RepresentationProjectiveCharts.scalarUnitEquiv _).symm
    (Units.map (NaiveOrthogonal.affineOverHomEquiv (algebra G χ)
      (affine (A := k) (algebra G χ)) (𝟙 _)).toRingHom.toMonoidHom (coordinateUnit G χ i))

/-- Its projection triangle holds as a whole regular map. -/
theorem coordinateCharacter_triangle (i : Fin N) : projection G χ ≫ coordinateCharacter G χ i=χ i := by
  apply (RepresentationProjectiveCharts.scalarUnitEquiv G).injective
  rw [RepresentationProjectiveCharts.scalarUnitEquiv_precompose]
  simp only [coordinateCharacter,MulEquiv.apply_symm_apply]
  apply Units.ext
  have h := NaiveOrthogonal.affineOverHomEquiv_comp (algebra G χ) (projection G χ)
    (𝟙 (affine (A := k) (algebra G χ)))
  have he := AlgHom.congr_fun h (coordinateUnit G χ i).val
  simpa [projection,coordinateUnit,generator,value] using he.symm

/-- The same image-coordinate ratio is a regular GL1 map. -/
def ratioCharacter (i j : Fin N) : affine (A := k) (algebra G χ) ⟶ Unitriangular.glObject k 1 :=
  coordinateCharacter G χ i * (coordinateCharacter G χ j)⁻¹

/-- The ratio keeps both forward/inverse character endpoints. -/
theorem ratioCharacter_triangle (i j : Fin N) :
    projection G χ ≫ ratioCharacter G χ i j=χ i*(χ j)⁻¹ := by
  rw [ratioCharacter,MonObj.comp_mul,GrpObj.comp_inv,coordinateCharacter_triangle,coordinateCharacter_triangle]
end LocalDensityMass.UnitCharacterImage

namespace LocalDensityMass.ScalarLinearGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance linearGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance linearGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable {D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D]

/-- Products and inverses of the scalar characters are group maps. -/
theorem ratio_group (a b : D ⟶ Unitriangular.glObject k 1) [IsMonHom a] [IsMonHom b] :
    IsMonHom (a*b⁻¹) := by
  have hp (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D) :
      (g*h)≫(a*b⁻¹)=(g≫(a*b⁻¹))*(h≫(a*b⁻¹)) := by
    apply (RepresentationProjectiveCharts.scalarUnitEquiv X).injective
    simp only [MonObj.comp_mul,GrpObj.comp_inv,MonObj.mul_comp,map_mul,map_inv,mul_inv_rev]
    apply Units.ext
    simp only [Units.val_mul]
    ring
  apply IntegralCyclicScheme.isMonHom_of_multiplication
  calc
    μ[D] ≫ (a*b⁻¹) = (fst D D≫(a*b⁻¹))*(snd D D≫(a*b⁻¹)) := by
      rw [MonObj.mul_eq_mul]
      exact hp _ _ _
    _ = ((a*b⁻¹) ⊗ₘ (a*b⁻¹)) ≫ μ[Unitriangular.glObject k 1] := by
      symm
      rw [MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

variable (δ : D ⟶ Unitriangular.glObject k 1)

/-- Scalar multiplication on the same polynomial Ga scheme. -/
def action : D ⊗ AdditiveGroupScheme.object k ⟶ AdditiveGroupScheme.object k :=
  (AdditiveGroupScheme.schemePointsMulEquiv k _).symm (Multiplicative.ofAdd
    ((RepresentationProjectiveCharts.scalarUnitEquiv _ (fst _ _≫δ)).val *
      CharacterIntersectionIdeals.value (snd D (AdditiveGroupScheme.object k))))

omit [GrpObj D] in
/-- Its regular coordinate equation holds on every Scheme. -/
theorem action_value (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ D) (x : X ⟶ AdditiveGroupScheme.object k) :
    CharacterIntersectionIdeals.value (lift g x ≫ action δ)=
      (RepresentationProjectiveCharts.scalarUnitEquiv X (g≫δ)).val * CharacterIntersectionIdeals.value x := by
  rw [CharacterIntersectionIdeals.value_comp]
  have hc : CharacterIntersectionIdeals.value (action δ)=
      (RepresentationProjectiveCharts.scalarUnitEquiv _ (fst D (AdditiveGroupScheme.object k)≫δ)).val *
        CharacterIntersectionIdeals.value (snd D (AdditiveGroupScheme.object k)) := by
    exact congrArg Multiplicative.toAdd ((AdditiveGroupScheme.schemePointsMulEquiv k _).apply_symm_apply _)
  rw [hc,map_mul,← CharacterIntersectionIdeals.value_comp,lift_snd]
  have hu := congrArg Units.val (RepresentationProjectiveCharts.scalarUnitEquiv_precompose
    (lift g x) (fst D (AdditiveGroupScheme.object k)≫δ))
  simp only [lift_fst_assoc] at hu
  change (RepresentationProjectiveCharts.scalarUnitEquiv X (g≫δ)).val=
    NaiveOrthogonal.globalPullback (lift g x)
      (RepresentationProjectiveCharts.scalarUnitEquiv _ (fst D (AdditiveGroupScheme.object k)≫δ)).val at hu
  rw [← hu]

variable [IsMonHom δ]

/-- The scalar map has its unit-action law. -/
theorem action_one (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k) :
    lift (1 : X ⟶ D) x ≫ action δ=x := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  change CharacterIntersectionIdeals.value (lift (1 : X ⟶ D) x ≫ action δ)=CharacterIntersectionIdeals.value x
  rw [action_value]
  simp only [MonObj.one_comp,map_one,Units.val_one,one_mul]

/-- The scalar map has its product-action law. -/
theorem action_mul (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D)
    (x : X ⟶ AdditiveGroupScheme.object k) :
    lift (g*h) x ≫ action δ=lift g (lift h x ≫ action δ) ≫ action δ := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  change CharacterIntersectionIdeals.value (lift (g*h) x ≫ action δ)=
    CharacterIntersectionIdeals.value (lift g (lift h x ≫ action δ) ≫ action δ)
  rw [action_value,action_value,action_value,MonObj.mul_comp,map_mul,Units.val_mul,mul_assoc]

omit [GrpObj D] [IsMonHom δ] in
/-- Scalar multiplication preserves the whole additive group on each Scheme test. -/
theorem action_additive (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D)
    (x y : X ⟶ AdditiveGroupScheme.object k) :
    lift g (x*y) ≫ action δ=(lift g x ≫ action δ)*(lift g y ≫ action δ) := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  change CharacterIntersectionIdeals.value (lift g (x*y) ≫ action δ)=
    CharacterIntersectionIdeals.value ((lift g x ≫ action δ)*(lift g y ≫ action δ))
  rw [show CharacterIntersectionIdeals.value ((lift g x ≫ action δ)*(lift g y ≫ action δ))=
    CharacterIntersectionIdeals.value (lift g x ≫ action δ)+CharacterIntersectionIdeals.value (lift g y ≫ action δ)
      from AdditiveGroupScheme.schemePoints_mul k X _ _,action_value,action_value,action_value]
  rw [show CharacterIntersectionIdeals.value (x*y)=CharacterIntersectionIdeals.value x+CharacterIntersectionIdeals.value y
    from AdditiveGroupScheme.schemePoints_mul k X x y,mul_add]
end LocalDensityMass.ScalarLinearGa

namespace LocalDensityMass.UnitCharacterImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance linearImageScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))

/-- On every Scheme the image character is the coordinate pair. -/
theorem coordinateCharacter_values (i : Fin N) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) (algebra G χ)) :
    (RepresentationProjectiveCharts.scalarUnitEquiv X (p≫coordinateCharacter G χ i)).val=
      NaiveOrthogonal.affineOverHomEquiv (algebra G χ) X p (generator G χ (i,false)) ∧
    ((RepresentationProjectiveCharts.scalarUnitEquiv X (p≫coordinateCharacter G χ i))⁻¹).val=
      NaiveOrthogonal.affineOverHomEquiv (algebra G χ) X p (generator G χ (i,true)) := by
  rw [RepresentationProjectiveCharts.scalarUnitEquiv_precompose]
  simp only [coordinateCharacter,MulEquiv.apply_symm_apply]
  have h := NaiveOrthogonal.affineOverHomEquiv_comp (algebra G χ) p
    (𝟙 (affine (A := k) (algebra G χ)))
  simp only [Category.comp_id] at h
  constructor
  · exact (AlgHom.congr_fun h (generator G χ (i,false))).symm
  · exact (AlgHom.congr_fun h (generator G χ (i,true))).symm

/-- The ratio uses the same forward coordinate and same inverse coordinate. -/
theorem ratioCharacter_value (i j : Fin N) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) (algebra G χ)) :
    (RepresentationProjectiveCharts.scalarUnitEquiv X (p≫ratioCharacter G χ i j)).val=
      NaiveOrthogonal.affineOverHomEquiv (algebra G χ) X p (generator G χ (i,false)) *
      NaiveOrthogonal.affineOverHomEquiv (algebra G χ) X p (generator G χ (j,true)) := by
  simp only [ratioCharacter,MonObj.comp_mul,GrpObj.comp_inv,map_mul,map_inv,Units.val_mul]
  rw [(coordinateCharacter_values G χ i X p).1,(coordinateCharacter_values G χ j X p).2]

variable [GrpObj G] [IsAffine G.left] [∀ i, IsMonHom (χ i)]
local instance linearImageGroup : GrpObj (affine (A := k) (algebra G χ)) := group G χ
local instance linearImageAffine : IsAffine (affine (A := k) (algebra G χ)).left := inferInstanceAs (IsAffine (Spec _))
local instance linearImageScalarAffine : IsAffine (Unitriangular.glObject k 1).left := inferInstanceAs (IsAffine (Spec _))
local instance linearImageProjectionGroup : IsMonHom (projection G χ) := projection_group G χ
variable [Flat (projection G χ).left] [Surjective (projection G χ).left]

/-- The flat-surjective group projection reflects both character diagrams. -/
theorem coordinateCharacter_group (i : Fin N) : IsMonHom (coordinateCharacter G χ i) := by
  exact AffineGroupQuotientDescent.factor_isMonHom (projection G χ)
    (AffineFaithfulFlatReflection.cover_coordinates (projection G χ) inferInstance inferInstance)
    (χ i) (coordinateCharacter G χ i) (coordinateCharacter_triangle G χ i)

/-- The image-coordinate ratio is a regular group character. -/
theorem ratioCharacter_group (i j : Fin N) : IsMonHom (ratioCharacter G χ i j) := by
  let := coordinateCharacter_group G χ i
  let := coordinateCharacter_group G χ j
  exact ScalarLinearGa.ratio_group _ _
end LocalDensityMass.UnitCharacterImage

namespace LocalDensityMass.ScalarLinearGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance equivariantGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance equivariantScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable {G D J : Over (NaiveOrthogonal.Base (A := k))}
  (q : G ⟶ D) (δ : D ⟶ Unitriangular.glObject k 1) (jGa : J ⟶ AdditiveGroupScheme.object k)
  (s : G ⊗ J ⟶ J) (α : D ⊗ J ⟶ J)

/-- The same product cover reflects equivariance of the closed coordinate. -/
theorem equivariance [IsAffine G.left] [IsAffine D.left] [IsAffine J.left]
    [Flat q.left] [Surjective q.left]
    (hα : (q ⊗ₘ 𝟙 J)≫α=s)
    (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) (x : X ⟶ J),
      CharacterIntersectionIdeals.value ((lift g x ≫ s)≫jGa)=
        (RepresentationProjectiveCharts.scalarUnitEquiv X ((g≫q)≫δ)).val *
          CharacterIntersectionIdeals.value (x≫jGa)) :
    α≫jGa=(𝟙 D ⊗ₘ jGa)≫action δ := by
  let : IsAffine (G ⊗ J).left := AffineKernelCharacterDefectDescent.product_affine G J
  let : IsAffine (D ⊗ J).left := AffineKernelCharacterDefectDescent.product_affine D J
  obtain ⟨hf,ht⟩ := AffineFaithfulFlatReflection.tensor_cover q (𝟙 J) inferInstance inferInstance inferInstance inferInstance
  let := hf; let := ht
  apply AffineCoverMorphismDescent.hom_ext (q ⊗ₘ 𝟙 J)
  rw [← Category.assoc,hα]
  apply (AdditiveGroupScheme.schemePointsMulEquiv k (G ⊗ J)).injective
  apply Multiplicative.toAdd.injective
  change CharacterIntersectionIdeals.value (s≫jGa)=_
  have hp : (q ⊗ₘ 𝟙 J)≫((𝟙 D ⊗ₘ jGa)≫action δ)=
      lift (fst G J≫q) (snd G J≫jGa)≫action δ := by
    rw [← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id,Category.id_comp]
    rfl
  rw [hp]
  change CharacterIntersectionIdeals.value (s≫jGa)=
    CharacterIntersectionIdeals.value (lift (fst G J≫q) (snd G J≫jGa)≫action δ)
  rw [action_value]
  simpa only [lift_fst_snd,Category.id_comp] using hs (G ⊗ J) (fst _ _) (snd _ _)

/-- Whole polynomial ideal stability under that explicit scalar action. No radical is taken. -/
theorem polynomial_ideal_stable
    (he : α≫jGa=(𝟙 D ⊗ₘ jGa)≫action δ) (p : Polynomial k)
    (hp : Polynomial.aeval (CharacterIntersectionIdeals.value jGa) p=0) :
    Polynomial.aeval
      ((RepresentationProjectiveCharts.scalarUnitEquiv (D ⊗ J) (fst D J≫δ)).val *
        CharacterIntersectionIdeals.value (snd D J≫jGa)) p=0 := by
  have ht : (𝟙 D ⊗ₘ jGa)≫action δ=lift (fst D J) (snd D J≫jGa)≫action δ := by rfl
  have hv := congrArg CharacterIntersectionIdeals.value he
  rw [ht,action_value,CharacterIntersectionIdeals.value_comp] at hv
  rw [← hv]
  have hm : (NaiveOrthogonal.globalPullback α).comp (Polynomial.aeval (CharacterIntersectionIdeals.value jGa))=
      Polynomial.aeval (NaiveOrthogonal.globalPullback α (CharacterIntersectionIdeals.value jGa)) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply,Polynomial.aeval_X]
  have h := AlgHom.congr_fun hm p
  simpa only [AlgHom.comp_apply,hp,map_zero] using h.symm
end LocalDensityMass.ScalarLinearGa

namespace LocalDensityMass.ScalarLinearGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance compatibleGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance compatibleScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable {G D J : Over (NaiveOrthogonal.Base (A := k))}
  (q : G ⟶ D) (δ : D ⟶ Unitriangular.glObject k 1) (jGa : J ⟶ AdditiveGroupScheme.object k)
  (s : G ⊗ J ⟶ J) (α : D ⊗ J ⟶ J)

/-- The exact regular equivariance triangle retains all Scheme tests. -/
theorem equivariance_tests (he : α≫jGa=(𝟙 D ⊗ₘ jGa)≫action δ)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x : X ⟶ J) :
    (lift g x≫α)≫jGa=lift g (x≫jGa)≫action δ := by
  rw [Category.assoc,he,← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc,lift_fst,lift_snd,tensorHom_fst,tensorHom_snd,Category.comp_id,lift_fst_assoc,lift_snd_assoc]

variable [GrpObj D] [GrpObj J] [IsMonHom jGa] [Mono jGa]

/-- The genuine closed embedding reflects addition, so each descended action is a group automorphism. -/
theorem equivariant_additive (he : α≫jGa=(𝟙 D ⊗ₘ jGa)≫action δ)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x y : X ⟶ J) :
    lift g (x*y)≫α=(lift g x≫α)*(lift g y≫α) := by
  apply (cancel_mono jGa).mp
  rw [MonObj.mul_comp,equivariance_tests δ jGa α he,equivariance_tests δ jGa α he,
    equivariance_tests δ jGa α he,MonObj.mul_comp,action_additive]

variable [GrpObj G]

/-- Complete output: descended action, scalar character, exact equivariance and whole ideal stability. -/
def EquivariantAction : Prop :=
  IsMonHom δ ∧ ∃ α : D ⊗ J ⟶ J,
    (q ⊗ₘ 𝟙 J)≫α=s ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ J), lift (1 : X ⟶ D) x≫α=x) ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D) (x : X ⟶ J),
      lift (g*h) x≫α=lift g (lift h x≫α)≫α) ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) (x : X ⟶ J),
      lift (g≫q) x≫α=lift g x≫s) ∧
    (∀ α' : D ⊗ J ⟶ J, (q ⊗ₘ 𝟙 J)≫α'=s → α'=α) ∧
    α≫jGa=(𝟙 D ⊗ₘ jGa)≫action δ ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x y : X ⟶ J),
      lift g (x*y)≫α=(lift g x≫α)*(lift g y≫α)) ∧
    (∀ p : Polynomial k, Polynomial.aeval (CharacterIntersectionIdeals.value jGa) p=0 →
      Polynomial.aeval ((RepresentationProjectiveCharts.scalarUnitEquiv (D ⊗ J) (fst D J≫δ)).val *
        CharacterIntersectionIdeals.value (snd D J≫jGa)) p=0)
end LocalDensityMass.ScalarLinearGa

namespace LocalDensityMass.TriangularLeadingLinear
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]
local instance actionLeadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance actionLeadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance actionLeadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance actionLeadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance actionLeadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance actionLeadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance actionLeadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance actionLeadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance actionLeadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance actionLeadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k


variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance actionIntersectionStageGroup : GrpObj (J).object := (J).group
local instance actionIntersectionStageHom : IsMonHom (J).inclusion := (J).isMonHom
local instance actionIntersectionStageClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local instance actionIntersectionStageMono : Mono (J).inclusion := Over.mono_of_mono_left _


local notation "s" => TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs

/-- EXACT whole selected-layer conclusion,including labels,closed Ga coordinates and the regular action. -/
def LastLayer (δ : Fin N → Fin N → (D ⟶ Unitriangular.glObject k 1)) : Prop :=
    (𝟙 (GroupSchemeKernel.object q) : GroupSchemeKernel.object q ⟶ GroupSchemeKernel.object q) ≠ 1 →
       ∃ (i : ℕ) (hi : i+1 < (Unitriangular.Preimage.LeadingGlobal.series f N).length)
      (d : ℕ) (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
      (a : {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)}),
      Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩) ∧
      ¬Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩=Unitriangular.Preimage.LeadingGlobal.stage f d (a::cs) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩=Unitriangular.Preimage.LeadingGlobal.stage f d cs ∧
      (letI := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
       let Jlast := Unitriangular.Preimage.LeadingIntersection.stage f d cs
       letI := Jlast.group
       let χ := Jlast.inclusion ≫ Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2
       IsMonHom χ ∧ Mono χ ∧ IsClosedImmersion χ.left ∧
       Function.Surjective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) Jlast.object χ) ∧
       (∃ e : (Polynomial k ⧸ RingHom.ker (Polynomial.aeval (CharacterIntersectionIdeals.value χ) :
         Polynomial k →ₐ[k] NaiveOrthogonal.globalRing Jlast.object).toRingHom) ≃ₐ[k] NaiveOrthogonal.globalRing Jlast.object,
         ∀ p : Polynomial k, e (Ideal.Quotient.mk _ p)=Polynomial.aeval (CharacterIntersectionIdeals.value χ) p) ∧
       TriangularLeadingAction.Descends q b c ρ ht f hf d cs ∧
       ScalarLinearGa.EquivariantAction q (δ a.val.1 a.val.2) χ
         (TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs))

end LocalDensityMass.TriangularLeadingLinear
