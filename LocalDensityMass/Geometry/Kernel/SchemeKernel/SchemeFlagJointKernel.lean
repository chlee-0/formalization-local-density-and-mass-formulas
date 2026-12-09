import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagDiagonal
import LocalDensityMass.Foundations.Representations.MultiplicativeCharacterIntersection
import LocalDensityMass.Foundations.Unipotence.UnitriangularScheme

/-! The entire finite joint diagonal kernel and its regular map to
EXISTING unitriangular matrices. Both arrays and the representation
kernel are retained. No scheme solvable series is inferred from points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj commutatorElement
universe u
namespace LocalDensityMass.TriangularCharacters
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  {n N : ℕ} (b : Basis (Fin n) k V) (c : Basis (Fin N) k V)
  (r : SchemeLinear.Representation H b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H),
    TriangularPoints.upper (arrays H b c r X p).matrix ∧
    TriangularPoints.upper (arrays H b c r X p).inverse)
local instance jointGL1Group : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance jointUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
local instance jointOldGLGroup : GrpObj (Unitriangular.glObject k n) := NaiveOrthogonal.groupObject 0

/-- The finite family includes every diagonal coordinate, even N=0. -/
def characters : List (MultiplicativeCharacterIntersection.Character H) :=
  List.ofFn (fun i : Fin N => ⟨character H b c r ht i,character_isMonHom H b c r ht i⟩)

/-- Joint character identities are exactly all diagonal-one equations. -/
theorem characters_identity_iff
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    (∀ χ ∈ characters H b c r ht, p ≫ χ.val = 1) ↔
      ∀ i : Fin N, (arrays H b c r X p).matrix i i = 1 := by
  constructor
  · intro hp i
    exact (character_identity_iff H b c r ht i X p).mp
      (hp _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro hp χ hχ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hχ
    exact (character_identity_iff H b c r ht i X p).mpr (hp i)

/-- Iterated unit pullbacks in the EXISTING closed-stage record. -/
def jointKernel : WholeCharacterIntersection.Stage H :=
  MultiplicativeCharacterIntersection.stage (characters H b c r ht)

local instance jointKernelGroup : GrpObj (jointKernel H b c r ht).object :=
  (jointKernel H b c r ht).group
local instance jointKernelInclusionGroup : IsMonHom (jointKernel H b c r ht).inclusion :=
  (jointKernel H b c r ht).isMonHom

/-- Every Scheme has a UNIQUE whole joint-kernel lift iff all diagonals are one. -/
theorem jointKernel_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    (∃! q : X ⟶ (jointKernel H b c r ht).object,
      q ≫ (jointKernel H b c r ht).inclusion = p) ↔
      ∀ i : Fin N, (arrays H b c r X p).matrix i i = 1 :=
  (MultiplicativeCharacterIntersection.unique_lift _ X p).trans
    (characters_identity_iff H b c r ht X p)

/-- Closed inclusion is normal on every scheme test. -/
theorem jointKernel_normal (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom (jointKernel H b c r ht).inclusion X).range.Normal :=
  MultiplicativeCharacterIntersection.inclusion_normal _ X

/-- Both full represented arrays of every joint-kernel point are unitriangular. -/
theorem jointKernel_entries (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ (jointKernel H b c r ht).object) :
    Unitriangular.entries (arrays H b c r X (q ≫ (jointKernel H b c r ht).inclusion)).matrix ∧
    Unitriangular.entries (arrays H b c r X (q ≫ (jointKernel H b c r ht).inclusion)).inverse := by
  have hd := (jointKernel_lift_iff H b c r ht X _).mp
    ⟨q,rfl,by
      intro z hz
      letI := (jointKernel H b c r ht).closed
      letI : Mono (jointKernel H b c r ht).inclusion := Over.mono_of_mono_left _
      exact (cancel_mono (jointKernel H b c r ht).inclusion).mp hz⟩
  have hu : diagonal H b c r ht X (q ≫ (jointKernel H b c r ht).inclusion) = 1 := by
    funext i
    exact Units.ext (hd i)
  exact ⟨TriangularPoints.unitriangular_entries (ht X _).1 (hd),
    TriangularPoints.unitriangular_entries (ht X _).2
      (fun i => congrArg (fun d : Fin N → (NaiveOrthogonal.globalRing X)ˣ => ((d i)⁻¹).val) hu)⟩

/-- Both-array unitriangular points of the same joint kernel. -/
def jointUnitriangularPoint (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ (jointKernel H b c r ht).object) :
    Unitriangular.Point k N (NaiveOrthogonal.globalRing X) :=
  ⟨arrays H b c r X (q ≫ (jointKernel H b c r ht).inclusion),
    jointKernel_entries H b c r ht X q⟩

def jointUnitriangularPointHom (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ (jointKernel H b c r ht).object) →*
      Unitriangular.Point k N (NaiveOrthogonal.globalRing X) where
  toFun := jointUnitriangularPoint H b c r ht X
  map_one' := Subtype.ext (by
    change arrays H b c r X ((1 : X ⟶ _) ≫ (jointKernel H b c r ht).inclusion) = 1
    rw [MonObj.one_comp,map_one])
  map_mul' p q := Subtype.ext (by
    change arrays H b c r X ((p*q) ≫ (jointKernel H b c r ht).inclusion) =
      arrays H b c r X (p ≫ (jointKernel H b c r ht).inclusion) *
        arrays H b c r X (q ≫ (jointKernel H b c r ht).inclusion)
    rw [MonObj.mul_comp,map_mul])

/-- The universal both-array point constructs a regular map to OLD UT. -/
def jointUnitriangularMorphism : (jointKernel H b c r ht).object ⟶ Unitriangular.object k N :=
  (Unitriangular.schemePointsMulEquiv k N _).symm
    (jointUnitriangularPoint H b c r ht _ (𝟙 _))

/-- Exact all-test both-array recovery, with no receiver geometry premise. -/
theorem jointUnitriangularMorphism_points
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ (jointKernel H b c r ht).object) :
    Unitriangular.schemePointsMulEquiv k N X (q ≫ jointUnitriangularMorphism H b c r ht) =
      jointUnitriangularPoint H b c r ht X q := by
  have he := (Unitriangular.schemeRepresented k N).homEquiv_comp q
    (jointUnitriangularMorphism H b c r ht)
  change Unitriangular.schemePointsMulEquiv k N X (q ≫ jointUnitriangularMorphism H b c r ht) =
    Unitriangular.pointMap (NaiveOrthogonal.globalPullback q)
      (Unitriangular.schemePointsMulEquiv k N _ (jointUnitriangularMorphism H b c r ht)) at he
  rw [jointUnitriangularMorphism,MulEquiv.apply_symm_apply] at he
  refine he.trans ?_
  apply Subtype.ext
  change (arrays H b c r _ ((𝟙 _) ≫ (jointKernel H b c r ht).inclusion)).map 0
    (NaiveOrthogonal.globalPullback q) = _
  rw [Category.id_comp,← arrays_precompose]
  rfl

/-- Both group diagrams are proved from the all-test array hom. -/
theorem jointUnitriangularMorphism_isMonHom : IsMonHom (jointUnitriangularMorphism H b c r ht) := by
  constructor
  · apply (Unitriangular.schemePointsMulEquiv k N _).injective
    have he := jointUnitriangularMorphism_points H b c r ht (𝟙_ _) (1 : (𝟙_ _) ⟶ _)
    change _ = jointUnitriangularPointHom H b c r ht _ 1 at he
    rw [map_one] at he
    have hu : toUnit (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) = 𝟙 _ := toUnit_unique _ _
    simpa only [Hom.one_def,hu,Category.id_comp] using
      he.trans (map_one (Unitriangular.schemePointsMulEquiv k N _)).symm
  · apply (Unitriangular.schemePointsMulEquiv k N _).injective
    let J := (jointKernel H b c r ht).object
    have he := jointUnitriangularMorphism_points H b c r ht (J ⊗ J) ((fst J J)*(snd J J))
    change _ = jointUnitriangularPointHom H b c r ht _ ((fst J J)*(snd J J)) at he
    rw [map_mul] at he
    change _ = jointUnitriangularPoint H b c r ht _ (fst J J) *
      jointUnitriangularPoint H b c r ht _ (snd J J) at he
    rw [← jointUnitriangularMorphism_points,← jointUnitriangularMorphism_points,← map_mul] at he
    have hh : (jointUnitriangularMorphism H b c r ht ⊗ₘ jointUnitriangularMorphism H b c r ht) =
        lift (fst J J ≫ jointUnitriangularMorphism H b c r ht)
          (snd J J ≫ jointUnitriangularMorphism H b c r ht) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [tensorHom_fst,tensorHom_snd,lift_fst,lift_snd] <;> rfl
    simpa only [Hom.mul_def,lift_fst_snd,Category.id_comp,hh] using he

/-- The UT factor retains EXACTLY the representation identity equation. -/
theorem jointUnitriangularMorphism_identity_iff
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ (jointKernel H b c r ht).object) :
    q ≫ jointUnitriangularMorphism H b c r ht = 1 ↔
      (q ≫ (jointKernel H b c r ht).inclusion) ≫ r.morphism = 1 := by
  rw [← (Unitriangular.schemePointsMulEquiv k N X).injective.eq_iff,
    jointUnitriangularMorphism_points,map_one]
  have hs : jointUnitriangularPoint H b c r ht X q = 1 ↔
      arrays H b c r X (q ≫ (jointKernel H b c r ht).inclusion) = 1 :=
    ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩
  rw [hs]
  let e := LoweringBasis.pointConjugateMulEquiv b c (NaiveOrthogonal.globalRing X)
  let a := NaiveOrthogonal.schemePointsMulEquiv (0 : Matrix (Fin n) (Fin n) k) X
  change e (a (_ ≫ r.morphism)) = 1 ↔ _
  rw [← map_one e,e.injective.eq_iff,← map_one a,a.injective.eq_iff]

end LocalDensityMass.TriangularCharacters
