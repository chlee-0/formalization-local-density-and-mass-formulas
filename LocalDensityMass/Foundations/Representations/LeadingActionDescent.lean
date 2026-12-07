import LocalDensityMass.Foundations.Unipotence.LeadingLayerAdditiveEmbedding
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.AffineFaithfulFlatReflection

/-! Whole regular action descent along the affine flat surjection.
No arbitrary-test lifts, reduced ideal or quotient certificate is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.WholeActionDescent
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
  {G D J : Over (NaiveOrthogonal.Base (A := k))}
  (q : G ⟶ D) [Flat q.left] [Surjective q.left]

variable [IsAffine G.left] [IsAffine D.left] [IsAffine J.left]
local instance actionTopProductAffine : IsAffine (G ⊗ J).left :=
  AffineKernelCharacterDefectDescent.product_affine G J
local instance actionBottomProductAffine : IsAffine (D ⊗ J).left :=
  AffineKernelCharacterDefectDescent.product_affine D J

/-- A whole kernel-pair equation descends the regular action map uniquely. -/
theorem exists_unique_map (s : G ⊗ J ⟶ J)
    (hrel : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ G) (x : X ⟶ J),
      g ≫ q=h ≫ q → lift g x ≫ s=lift h x ≫ s) :
    ∃! a : D ⊗ J ⟶ J, (q ⊗ₘ 𝟙 J) ≫ a=s := by
  obtain ⟨hf,hs⟩ := AffineFaithfulFlatReflection.tensor_cover q (𝟙 J) inferInstance inferInstance inferInstance inferInstance
  let := hf; let := hs
  let : IsAffineHom (q ⊗ₘ 𝟙 J).left := inferInstance
  apply AffineCoverMorphismDescent.exists_unique_factor
  intro X x y hxy
  have hg : (x ≫ fst G J) ≫ q=(y ≫ fst G J) ≫ q := by
    simpa only [Category.assoc,tensorHom_fst] using congrArg (fun t => t ≫ fst D J) hxy
  have hj : x ≫ snd G J=y ≫ snd G J := by
    simpa only [Category.assoc,tensorHom_snd,Category.comp_id] using congrArg (fun t => t ≫ snd D J) hxy
  have h := hrel X (x≫fst G J) (y≫fst G J) (x≫snd G J) hg
  calc
    x ≫ s = lift (x≫fst G J) (x≫snd G J) ≫ s := by rw [lift_comp_fst_snd]
    _ = lift (y≫fst G J) (x≫snd G J) ≫ s := h
    _ = lift (y≫fst G J) (y≫snd G J) ≫ s := congrArg (fun v => lift (y≫fst G J) v ≫ s) hj
    _ = y ≫ s := by rw [lift_comp_fst_snd]

omit [Flat q.left] [Surjective q.left] [IsAffine G.left] [IsAffine D.left] [IsAffine J.left] in
/-- The descended map retains its regular triangle on every Scheme. -/
theorem on_tests (s : G ⊗ J ⟶ J) (a : D ⊗ J ⟶ J) (ha : (q ⊗ₘ 𝟙 J) ≫ a=s)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) (x : X ⟶ J) :
    lift (g≫q) x ≫ a=lift g x ≫ s := by
  have ht : lift (g≫q) x=lift g x ≫ (q ⊗ₘ 𝟙 J) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc,lift_fst,lift_snd,tensorHom_fst,tensorHom_snd,Category.comp_id,lift_fst_assoc]
  rw [ht,Category.assoc,ha]

variable [GrpObj G] [GrpObj D] [IsMonHom q]

omit [Flat q.left] [Surjective q.left] [IsAffine G.left] [IsAffine D.left] [IsAffine J.left] in
/-- The unit law gives the descended unit law without a test lift. -/
theorem one (s : G ⊗ J ⟶ J) (a : D ⊗ J ⟶ J) (ha : (q ⊗ₘ 𝟙 J) ≫ a=s)
    (h : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ J), lift (1 : X ⟶ G) x ≫ s=x)
    (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ J) : lift (1 : X ⟶ D) x ≫ a=x := by
  simpa only [MonObj.one_comp] using (on_tests q s a ha X 1 x).trans (h X x)

/-- The same pair cover reflects the whole regular multiplication action law. -/
theorem mul (s : G ⊗ J ⟶ J) (a : D ⊗ J ⟶ J) (ha : (q ⊗ₘ 𝟙 J) ≫ a=s)
    (h : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ G) (x : X ⟶ J),
      lift (g*h) x ≫ s=lift g (lift h x ≫ s) ≫ s)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g h' : X ⟶ D) (x : X ⟶ J) :
    lift (g*h') x ≫ a=lift g (lift h' x ≫ a) ≫ a := by
  let A := D ⊗ (D ⊗ J)
  let B := G ⊗ (G ⊗ J)
  let p : B ⟶ A := q ⊗ₘ (q ⊗ₘ 𝟙 J)
  let d₁ : A ⟶ D := fst _ _
  let d₂ : A ⟶ D := snd _ _ ≫ fst _ _
  let z : A ⟶ J := snd _ _ ≫ snd _ _
  have he : lift (d₁*d₂) z ≫ a=lift d₁ (lift d₂ z ≫ a) ≫ a := by
    let : IsAffine (G ⊗ J).left := AffineKernelCharacterDefectDescent.product_affine G J
    let : IsAffine (D ⊗ J).left := AffineKernelCharacterDefectDescent.product_affine D J
    let : IsAffine B.left := AffineKernelCharacterDefectDescent.product_affine G (G ⊗ J)
    let : IsAffine A.left := AffineKernelCharacterDefectDescent.product_affine D (D ⊗ J)
    obtain ⟨hf,hs⟩ := AffineFaithfulFlatReflection.tensor_cover q (𝟙 J) inferInstance inferInstance inferInstance inferInstance
    obtain ⟨hf',hs'⟩ := AffineFaithfulFlatReflection.tensor_cover q (q ⊗ₘ 𝟙 J) inferInstance inferInstance hf hs
    let : Flat p.left := hf'
    let : Surjective p.left := hs'
    let : IsAffineHom p.left := inferInstance
    apply AffineCoverMorphismDescent.hom_ext p
    simp only [p,d₁,d₂,z,comp_lift_assoc,MonObj.comp_mul,
      tensorHom_fst,tensorHom_snd,tensorHom_snd_assoc,Category.comp_id]
    simp only [← Category.assoc (snd G (G ⊗ J)) (fst G J) q]
    rw [← MonObj.mul_comp,on_tests q s a ha,on_tests q s a ha,on_tests q s a ha]
    exact h B (fst _ _) (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)

  have ht := congrArg (fun t => lift g (lift h' x) ≫ t) he
  simpa only [d₁,d₂,z,Category.assoc,comp_lift,comp_lift_assoc,MonObj.comp_mul,lift_fst,lift_snd,lift_fst_assoc,lift_snd_assoc] using ht


omit [IsAffine D.left] [IsAffine J.left] in
/-- The unit and product laws give both inverse-action laws on every test. -/
theorem inverse (a : D ⊗ J ⟶ J)
    (h1 : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ J), lift (1 : X ⟶ D) x ≫ a=x)
    (hm : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D) (x : X ⟶ J),
      lift (g*h) x ≫ a=lift g (lift h x ≫ a) ≫ a)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x : X ⟶ J) :
    (lift g (lift g⁻¹ x ≫ a) ≫ a=x) ∧ (lift g⁻¹ (lift g x ≫ a) ≫ a=x) := by
  constructor <;> rw [← hm]
  · rw [mul_inv_cancel,h1]
  · rw [inv_mul_cancel,h1]

end LocalDensityMass.WholeActionDescent

namespace LocalDensityMass.TriangularLeadingAction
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

/-- Whole tests of the finite-intersection conjugation. -/
theorem conjugation_tests (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) (x : X ⟶ (J).object) :
    (lift g x ≫ s) ≫ (J).inclusion =
      lift g (x≫(J).inclusion) ≫ TriangularKernelDepth.conjugation q b c ρ ht f hf d := by
  rw [Category.assoc,TriangularLeadingIntersection.conjugation_triangle]
  simp only [comp_lift_assoc,lift_fst,lift_snd_assoc]

/-- Inclusion reflection proves the whole unit action law. -/
theorem conjugation_one (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J).object) :
    lift (1 : X ⟶ G) x ≫ s=x := by
  apply (cancel_mono (J).inclusion).mp
  rw [conjugation_tests,TriangularKernelDepth.conjugation_one]

/-- Inclusion reflection proves the whole product action law. -/
theorem conjugation_mul (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ G) (x : X ⟶ (J).object) :
    lift (g*h) x ≫ s=lift g (lift h x ≫ s) ≫ s := by
  apply (cancel_mono (J).inclusion).mp
  rw [conjugation_tests,conjugation_tests,conjugation_tests,TriangularKernelDepth.conjugation_mul]

/-- The restricted coordinate retains its both-array leading-ratio equation. -/
theorem coordinate_conjugation (i j : Fin N) (hij : j.val=i.val+(d+1))
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) (x : X ⟶ (J).object) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X ((lift g x ≫ s) ≫
      ((J).inclusion ≫ Unitriangular.Preimage.Leading.map f d i j))).toAdd =
      (TriangularCharacters.arrays G b c ρ X g).matrix i i *
      (AdditiveGroupScheme.schemePointsMulEquiv k X (x≫((J).inclusion ≫ Unitriangular.Preimage.Leading.map f d i j))).toAdd *
      (TriangularCharacters.arrays G b c ρ X g).inverse j j := by
  rw [← Category.assoc,conjugation_tests]
  exact TriangularKernelDepth.leading_conjugation q b c ρ ht f hf d i j hij X g (x≫(J).inclusion)

/-- The exact regular-map triangle,all-Scheme action laws and uniqueness. -/
def Descends : Prop :=
    ∃ a : D ⊗ (J).object ⟶ (J).object,
      (q ⊗ₘ 𝟙 (J).object) ≫ a=s ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J).object), lift (1 : X ⟶ D) x ≫ a=x) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D) (x : X ⟶ (J).object),
        lift (g*h) x ≫ a=lift g (lift h x ≫ a) ≫ a) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) (x : X ⟶ (J).object),
        lift (g≫q) x ≫ a=lift g x ≫ s) ∧
      (∀ a' : D ⊗ (J).object ⟶ (J).object, (q ⊗ₘ 𝟙 (J).object)≫a'=s → a'=a)

/-- EXACT whole selected-layer conclusion,including labels,closed Ga coordinates and the regular action. -/
def LastLayer : Prop :=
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
       TriangularLeadingAction.Descends q b c ρ ht f hf d cs)

variable [IsAffine G.left] [IsAffine D.left] [Flat q.left] [Surjective q.left]
local instance actionKernelAffine : IsAffine (GroupSchemeKernel.object (k := k) q).left := by
  let : IsClosedImmersion (GroupSchemeKernel.inclusion (k := k) q).left := GroupSchemeKernel.inclusion_closed q
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (k := k) q).left
local instance actionDepthAffine : IsAffine (Unitriangular.Preimage.object (k := k) f d).left := by
  let : IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
    ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
  exact isAffine_of_isAffineHom (Unitriangular.Preimage.inclusion (k := k) f d).left
local instance actionIntersectionAffine : IsAffine (J).object.left := isAffine_of_isAffineHom (J).inclusion.left

/-- Equal diagonal fibres suffice for unique whole regular action descent. -/
theorem exists_action (i j : Fin N) (hij : j.val=i.val+(d+1))
    [Mono ((J).inclusion ≫ Unitriangular.Preimage.Leading.map f d i j)]
    (hdiag : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ G),
      g≫q=h≫q → (TriangularCharacters.arrays G b c ρ X g).matrix i i=(TriangularCharacters.arrays G b c ρ X h).matrix i i ∧
        (TriangularCharacters.arrays G b c ρ X g).inverse j j=(TriangularCharacters.arrays G b c ρ X h).inverse j j) :
    Descends q b c ρ ht f hf d cs := by
  have hrel (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ G) (x : X ⟶ (J).object) (he : g≫q=h≫q) :
      lift g x ≫ s=lift h x ≫ s := by
    apply (cancel_mono ((J).inclusion ≫ Unitriangular.Preimage.Leading.map f d i j)).mp
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    rw [coordinate_conjugation q b c ρ ht f hf d cs i j hij,
      coordinate_conjugation q b c ρ ht f hf d cs i j hij,(hdiag X g h he).1,(hdiag X g h he).2]
  obtain ⟨a,ha,hu⟩ := WholeActionDescent.exists_unique_map q s hrel
  exact ⟨a,ha,WholeActionDescent.one q s a ha (conjugation_one q b c ρ ht f hf d cs),
    WholeActionDescent.mul q s a ha (conjugation_mul q b c ρ ht f hf d cs),
    WholeActionDescent.on_tests q s a ha,hu⟩
end LocalDensityMass.TriangularLeadingAction
