import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineSchemeTestExt
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitLeftFibers
import Mathlib.AlgebraicGeometry.Pullbacks
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Flat

/-! Descent of whole subgroup multiplication to the retained orbit. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.Comodule
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitDescent

open AffineEtaleReduction

universe u

section TensorCover

variable {k Q H : Type u} [CommRing k] [CommRing Q] [CommRing H]
  [Algebra k Q] [Algebra k H]

local notation "Base" => NaiveOrthogonal.Base (A := k)
local notation "S" => affine (A := k) Q
local notation "E" => affine (A := k) H
local notation "X" => affine (A := k) (Q ⊗[k] H)
private def leftMap : X ⟶ S :=
  affineMap (Algebra.TensorProduct.includeLeft : Q →ₐ[k] Q ⊗[k] H)

private def rightMap : X ⟶ E :=
  affineMap (Algebra.TensorProduct.includeRight : H →ₐ[k] Q ⊗[k] H)

local notation "l" => leftMap (k := k) (Q := Q) (H := H)
local notation "r" => rightMap (k := k) (Q := Q) (H := H)

private abbrev target (Q : Type u) [CommRing Q] [Algebra k Q] (O : Over Base) : Over Base :=
  Over.mk (pullback.snd O.hom (affine (A := k) Q).hom ≫ (affine (A := k) Q).hom)

private def pairOver {B : Scheme.{u}} {Z Y T : Over B} (a : Z ⟶ Y) (b : Z ⟶ T) :
    Z ⟶ Over.mk (pullback.snd Y.hom T.hom ≫ T.hom) :=
  Over.homMk (pullback.lift a.left b.left (a.w.trans b.w.symm)) (by
    change pullback.lift a.left b.left (a.w.trans b.w.symm) ≫
      (pullback.snd Y.hom T.hom ≫ T.hom) = Z.hom
    rw [← Category.assoc, pullback.lift_snd]
    exact b.w)

variable {O : Over (NaiveOrthogonal.Base (A := k))}
  (q : affine (A := k) H ⟶ O)

private def cover : X ⟶ target Q O :=
  pairOver (Z := X) (Y := O) (T := S) (r ≫ q) l

private theorem cover_fst :
    (cover q (Q := Q)).left ≫ pullback.fst O.hom (S).hom = (r).left ≫ q.left :=
  pullback.lift_fst _ _ _

private theorem cover_snd :
    (cover q (Q := Q)).left ≫ pullback.snd O.hom (S).hom = (l).left :=
  pullback.lift_snd _ _ _

private theorem cover_isPullback :
    IsPullback (cover q (Q := Q)).left (r).left (pullback.fst O.hom (S).hom) q.left := by
  apply IsPullback.flip
  refine IsPullback.of_bot ?_ (cover_fst q (Q := Q)).symm (IsPullback.of_hasPullback O.hom (S).hom)
  rw [cover_snd, q.w]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k Q H)).flip

private theorem cover_properties [IsAffineHom q.left] [Flat q.left] [Surjective q.left] :
    IsAffineHom (cover q (Q := Q)).left ∧ Flat (cover q (Q := Q)).left ∧
      Surjective (cover q (Q := Q)).left := by
  let h := (cover_isPullback q (Q := Q)).flip
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom) h inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) h inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) h inferInstance⟩

variable (mul : H →ₐ[k] Q ⊗[k] H)

private theorem sender_compatible
    (hpoints : ∀ (A : Type u) [CommRing A] [Algebra k A]
      (a b : Q ⊗[k] H →ₐ[k] A),
      a.comp (Algebra.TensorProduct.includeLeft : Q →ₐ[k] Q ⊗[k] H) =
        b.comp (Algebra.TensorProduct.includeLeft : Q →ₐ[k] Q ⊗[k] H) →
      (affineMap (a.comp (Algebra.TensorProduct.includeRight (R := k) (A := Q))) ≫ q =
        affineMap (b.comp (Algebra.TensorProduct.includeRight (R := k) (A := Q))) ≫ q) →
      affineMap (a.comp mul) ≫ q = affineMap (b.comp mul) ≫ q)
    (W : Over Base) (a b : W ⟶ X)
    (hab : a ≫ cover q = b ≫ cover q) :
    a ≫ (affineMap mul ≫ q) = b ≫ (affineMap mul ≫ q) := by
  apply AffineSchemeTest.hom_ext
  intro A _ _ t
  let a' := coordinates (Q ⊗[k] H) (t ≫ a)
  let b' := coordinates (Q ⊗[k] H) (t ≫ b)
  have ha' : affineMap a' = t ≫ a := affineMap_coordinates _ _
  have hb' : affineMap b' = t ≫ b := affineMap_coordinates _ _
  have h := congrArg (fun f ↦ t ≫ f) hab
  simp only [← Category.assoc, ← ha', ← hb'] at h ⊢
  have hfirst : affineMap a' ≫ l = affineMap b' ≫ l := by
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, Category.assoc, cover_snd] using
      congrArg (fun f ↦ f.left ≫ pullback.snd O.hom (S).hom) h
  have hsecond : affineMap a' ≫ r ≫ q = affineMap b' ≫ r ≫ q := by
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, Category.assoc, cover_fst] using
      congrArg (fun f ↦ f.left ≫ pullback.fst O.hom (S).hom) h
  have hfirst' := congrArg (coordinates Q) hfirst
  simp only [leftMap, ← affineMap_comp, coordinates_affineMap] at hfirst'
  simp only [rightMap, ← Category.assoc, ← affineMap_comp] at hsecond
  simpa only [affineMap_comp, ← Category.assoc] using hpoints A a' b' hfirst' hsecond

end TensorCover

open DualWeightChartPullback ProjectiveOrbitLeftFibers

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
  (m : M) (hm : Module.IsUnimodular k m)

private def orbitProjection :
    affine (A := k) G ⟶ Over.mk (projectiveOrbitToSpec (H := G) m hm) :=
  Over.homMk (toProjectiveOrbit (H := G) m hm)
    (toProjectiveOrbit_projectiveOrbitToSpec (H := G) m hm)

variable (J : HopfIdeal k G)

local notation "SubgroupRing" => G ⧸ J.toIdeal
local notation "O" => Over.mk (projectiveOrbitToSpec (H := G) m hm)
local notation "X" => affine (A := k) (SubgroupRing ⊗[k] G)

/-- The target is the product of the retained orbit with the whole subgroup. -/
abbrev subgroupOrbitTarget : Over (NaiveOrthogonal.Base (A := k)) := target SubgroupRing (O)

/-- The tensor source covers the product by the orbit projection and the subgroup projection. -/
def subgroupOrbitCover : X ⟶ subgroupOrbitTarget G m hm J :=
  cover (Q := SubgroupRing) (orbitProjection G m hm)

/-- Multiply on the left by the universal point of the whole subgroup and take its orbit. -/
def subgroupOrbitSender : X ⟶ O :=
  affineMap (subgroupLeftMul J) ≫ orbitProjection G m hm

/-- The cover on the tensor source is the base change of the orbit projection. -/
theorem subgroupOrbitCover_isPullback :
    IsPullback (subgroupOrbitCover G m hm J).left
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : G →ₐ[k] SubgroupRing ⊗[k] G).toRingHom))
      (pullback.fst (projectiveOrbitToSpec (H := G) m hm) (affine (A := k) SubgroupRing).hom)
      (toProjectiveOrbit (H := G) m hm) :=
  cover_isPullback (Q := SubgroupRing) (orbitProjection G m hm)

/-- Affine tests and the all-algebra orbit fibers detect compatibility on every scheme. -/
theorem subgroupOrbitSender_compatible
    (W : Over (NaiveOrthogonal.Base (A := k))) (a b : W ⟶ X)
    (hab : a ≫ subgroupOrbitCover G m hm J = b ≫ subgroupOrbitCover G m hm J) :
    a ≫ subgroupOrbitSender G m hm J = b ≫ subgroupOrbitSender G m hm J := by
  refine sender_compatible (Q := SubgroupRing) (orbitProjection G m hm) (subgroupLeftMul J) ?_ W a b hab
  intro A _ _ r s hfirst hsecond
  apply Over.OverMorphism.ext
  exact (retainedOrbit_subgroupLeftMul_fiber_iff G m hm J
    (CommAlgCat.of k A) r s hfirst).mpr (congrArg (fun f ↦ f.left) hsecond)

/-- The joint morphism on the subgroup and the retained orbit is uniquely
determined by the multiplication triangle on the tensor source. -/
theorem existsUnique_subgroupOrbitFactor [_root_.IsReduced G] :
    ∃! action : subgroupOrbitTarget G m hm J ⟶ O,
      subgroupOrbitCover G m hm J ≫ action = subgroupOrbitSender G m hm J := by
  let : IsAffineHom (orbitProjection G m hm).left :=
    instIsAffineHomToProjectiveOrbit (H := G) m hm
  let : Flat (orbitProjection G m hm).left := instFlatToProjectiveOrbit (H := G) m hm
  let : Surjective (orbitProjection G m hm).left :=
    instSurjectiveToProjectiveOrbit (H := G) m hm
  have hp := cover_properties (Q := SubgroupRing) (orbitProjection G m hm)
  let : IsAffineHom (subgroupOrbitCover G m hm J).left := hp.1
  let : Flat (subgroupOrbitCover G m hm J).left := hp.2.1
  let : Surjective (subgroupOrbitCover G m hm J).left := hp.2.2
  exact AffineCoverMorphismDescent.exists_unique_factor
    (subgroupOrbitCover G m hm J) (subgroupOrbitSender G m hm J)
    (subgroupOrbitSender_compatible G m hm J)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitDescent
