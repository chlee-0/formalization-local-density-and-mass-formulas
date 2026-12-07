import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelProjectiveModel
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient

/-! # Properness transfer between orbit models for the same stabilizer

Once a proper orbit model is available for the whole stabilizer,
the fppf quotient identifies it with the retained orbit scheme.
Properness then gives closed range for the projective orbit map.
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedBorelOrbitProper

universe u v w

private noncomputable def isoOfRestrictedPointsIso {C : Type v} {D : Type w}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [K.Subcanonical] [F.IsContinuous J K] [F.IsCoverDense K] [F.IsLocallyFull K]
    {X Y : D}
    (e : ((F.op ⋙ yoneda.obj X) ⋙ uliftFunctor.{u + 1, u}) ≅
      ((F.op ⋙ yoneda.obj Y) ⋙ uliftFunctor.{u + 1, u})) : X ≅ Y := by
  let R := F.sheafPushforwardContinuous (Type (u + 1)) J K
  let P := R ⋙ sheafToPresheaf J (Type (u + 1))
  let hP : P.FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful R).comp (fullyFaithfulSheafToPresheaf J _)
  let h := (K.fullyFaithfulUliftYoneda : (GrothendieckTopology.uliftYoneda.{u + 1} K).FullyFaithful).comp hP
  refine h.preimageIso ?_
  change (F.op ⋙ (yoneda.obj X ⋙ uliftFunctor.{u + 1, u})) ≅
    (F.op ⋙ (yoneda.obj Y ⋙ uliftFunctor.{u + 1, u}))
  exact (Functor.associator _ _ _).symm ≪≫ e ≪≫ Functor.associator _ _ _

private theorem properAndClosedRangeOfIso {Y O P S : Scheme.{u}}
    (y : Y ⟶ S) (o : O ⟶ S) (i : O ⟶ P) (q : P ⟶ S) (h : i ≫ q = o)
    [IsProper y] [IsSeparated q] (e : Over.mk y ≅ Over.mk o) :
    IsProper o ∧ IsClosed (Set.range i) := by
  have hw : e.inv.left ≫ y = o := Over.w e.inv
  let _ : IsIso e.inv.left := by
    change IsIso ((Over.forget S).map e.inv)
    infer_instance
  have ho : IsProper o := by
    rw [← hw]
    infer_instance
  let _ : IsProper (i ≫ q) := h.symm ▸ ho
  let _ : IsProper i := IsProper.of_comp i q
  exact ⟨ho, by simpa only [Set.image_univ] using i.isClosedMap Set.univ isClosed_univ⟩

section Orbit

open TauCeti TauCeti.Comodule

variable {k M N : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]
  [AddCommGroup N] [Module k N] [Comodule k G N] [Module.Finite k N]

private noncomputable def quotientIsoOfLine (B : HopfIdeal k G) (m : M)
    (hm : Module.IsUnimodular k m) (hline : (k ∙ m).stabilizerHopfIdeal G = B) :
    CommHopfAlgCat.fppfHomogeneousQuotient G.obj B ≅
      projectiveOrbitPointsSheaf (H := G.obj) m hm := by
  apply fppfHomogeneousQuotientIsoProjectiveOrbitPoints B m hm
  intro A g h
  rw [← projectiveOrbitMap_SpecMap_eq_iff_exists_units_matrixCoefficient m hm]
  exact (BorelProjectiveModel.projectiveOrbit_fiber_iff G B m hm hline A g h).symm

/-- Two lines with the same whole stabilizer represent the same homogeneous
quotient, giving an isomorphism of their orbit schemes over the base. -/
noncomputable def projectiveOrbitIsoOfSameStabilizer (B : HopfIdeal k G)
    (n : N) (hn : Module.IsUnimodular k n) (hN : (k ∙ n).stabilizerHopfIdeal G = B)
    (m : M) (hm : Module.IsUnimodular k m) (hM : (k ∙ m).stabilizerHopfIdeal G = B) :
    Over.mk (projectiveOrbitToSpec (H := G) n hn) ≅
      Over.mk (projectiveOrbitToSpec (H := G) m hm) := by
  let _ : (algSpec (CommRingCat.of k)).Full :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  let e := (quotientIsoOfLine G B n hn hN).symm ≪≫ quotientIsoOfLine G B m hm hM
  have h : (projectiveOrbitPointsSheaf (H := G.obj) n hn).obj ≅
      (projectiveOrbitPointsSheaf (H := G.obj) m hm).obj :=
    (sheafToPresheaf (CommAlgCat.fppfTopology k) (Type (u + 1))).mapIso e
  apply isoOfRestrictedPointsIso (algSpec (CommRingCat.of k)) (CommAlgCat.fppfTopology k)
    (Scheme.fppfTopology.over (Spec (.of k)))
  simpa only [projectiveOrbitPointsSheaf_obj] using h

/-- A proper orbit model for the same whole stabilizer gives properness and
closed range for the retained orbit and its orbit map. -/
theorem properAndClosedRangeOfSameStabilizer (B : HopfIdeal k G)
    (n : N) (hn : Module.IsUnimodular k n) (hN : (k ∙ n).stabilizerHopfIdeal G = B)
    (m : M) (hm : Module.IsUnimodular k m) (hM : (k ∙ m).stabilizerHopfIdeal G = B)
    (hproper : IsProper (projectiveOrbitToSpec (H := G) n hn)) :
    IsProper (projectiveOrbitToSpec (H := G) m hm) ∧
      IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)) := by
  let _ : IsProper (projectiveOrbitToSpec (H := G) n hn) := hproper
  obtain ⟨hproperM, hclosed⟩ := properAndClosedRangeOfIso
    (projectiveOrbitToSpec (H := G) n hn) (projectiveOrbitToSpec (H := G) m hm)
    (projectiveOrbitι (H := G) m hm) (SymmetricAlgebra.projToSpec k (Module.Dual k M))
    rfl (projectiveOrbitIsoOfSameStabilizer G B n hn hN m hm hM)
  exact ⟨hproperM, range_projectiveOrbitι (H := G) m hm ▸ hclosed⟩

end Orbit

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedBorelOrbitProper
