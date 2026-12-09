import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.CategoryTheory.Limits.Shapes.Connected

/-! Whole module finiteness descends by finite tensor generators and
faithful reflection of a finite-generator surjection. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FiniteFaithfulTensor
universe u
variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- Finite tensor generators supply finitely many vectors.
Faithful-flat tensor reflection proves that those vectors span the whole module. -/
theorem finite [Module.FaithfullyFlat R S] [Module.Finite S (S ⊗[R] M)] :
    Module.Finite R M := by
  classical
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := S) (M := S ⊗[R] M)
  choose d a v hv using fun i : Fin n => TensorProduct.exists_sum_tmul_eq (s i)
  let f : ((Σ i : Fin n, Fin (d i)) → R) →ₗ[R] M :=
    (Pi.basisFun R _).constr R (fun ij => v ij.1 ij.2)
  have hF : Function.Surjective (f.baseChange S) := by
    rw [← LinearMap.range_eq_top,eq_top_iff,← hs,Submodule.span_le,Set.range_subset_iff]
    intro i
    refine ⟨∑ j : Fin (d i), a i j ⊗ₜ[R] (Pi.basisFun R _) ⟨i,j⟩,?_⟩
    simp only [map_sum,LinearMap.baseChange_tmul]
    simp only [f,Module.Basis.constr_basis]
    exact (hv i).symm
  have hf : Function.Surjective f :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S f).mp hF
  exact Module.Finite.of_surjective f hf

end LocalDensityMass.FiniteFaithfulTensor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFaithfulTensor
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- A finite whole group kernel makes the first kernel-pair projection
finite, through the right-action scheme isomorphism. -/
theorem kernelPair_fst_finite
    {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
    (f : G ⟶ H) [IsMonHom f] (hK : IsFinite (GroupSchemeKernel.object f).hom) :
    IsFinite (pullback.fst f f).left := by
  let K := GroupSchemeKernel.object f
  letI : IsFinite K.hom := hK
  have hf : IsFinite (fst G K).left := by
    change IsFinite (pullback.fst G.hom K.hom)
    infer_instance
  letI : IsFinite (fst G K).left := hf
  have hcomp : IsFinite ((GroupKernelPair.iso f).inv.left ≫ (fst G K).left) := inferInstance
  have he : (GroupKernelPair.iso f).inv.left ≫ (fst G K).left = (pullback.fst f f).left :=
    congrArg (fun t => t.left) (GroupKernelPair.fromPair_fst f)
  exact he ▸ hcomp


/-- True affine self-pullback finiteness descends through entire
faithfully flat coordinates. The two scheme projections are used. -/
theorem affine_finite_of_pair
    {G H : Over (NaiveOrthogonal.Base (A := k))} [IsAffine G.left] [IsAffine H.left]
    (f : G ⟶ H) (hff : f.left.appTop.hom.FaithfullyFlat)
    (hpair : IsFinite (pullback.fst f f).left) : IsFinite f.left := by
  let R := NaiveOrthogonal.globalRing H
  let S := NaiveOrthogonal.globalRing G
  let φ := NaiveOrthogonal.globalPullback f
  letI : Algebra R S := φ.toRingHom.toAlgebra
  letI : Module.FaithfullyFlat R S := (RingHom.faithfullyFlat_algebraMap_iff).mp hff
  let a := (Over.forget _).mapIso (ComponentAffine.globalIso G)
  let b := (Over.forget _).mapIso (ComponentAffine.globalIso H)
  let j := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have hj : f.left ≫ b.hom = a.hom ≫ j := by
    exact (congrArg (fun t => t.left) (AffineFieldFlat.coordinate_square f)).symm
  have hc : IsPullback ((pullback.fst f f).left ≫ a.hom)
      ((pullback.snd f f).left ≫ a.hom) j j :=
    ((IsPullback.of_hasPullback f f).map (Over.forget _)).of_iso
      (Iso.refl _) a a b (by simp) (by simp) hj hj
  have ht := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S S)
  let e := hc.isoIsPullback (Spec (CommRingCat.of S)) (Spec (CommRingCat.of S)) ht
  have he : e.inv ≫ ((pullback.fst f f).left ≫ a.hom) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] S)) :=
    hc.isoIsPullback_inv_fst _ _ ht
  letI : IsFinite (pullback.fst f f).left := hpair
  have hs : IsFinite (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] S))) := by
    rw [← he]
    infer_instance
  letI : Module.Finite S (S ⊗[R] S) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hs)
  have hfin : φ.toRingHom.Finite := RingHom.finite_algebraMap.mpr (finite (R := R) (S := S) (M := S))
  have hspec : IsFinite (AffineEtaleReduction.affineMap φ).left := (IsFinite.SpecMap_iff _).mpr hfin
  letI : IsFinite j := hspec
  have hcomp : IsFinite ((a.hom ≫ j) ≫ b.inv) := inferInstance
  have he : (a.hom ≫ j) ≫ b.inv = f.left :=
    (congrArg (fun z => z ≫ b.inv) hj.symm).trans
      ((Category.assoc f.left b.hom b.inv).trans
        ((congrArg (fun z => f.left ≫ z) b.hom_inv_id).trans (Category.comp_id f.left)))
  exact he ▸ hcomp


/-- A faithfully flat affine group map with finite whole kernel is
finite. No reducedness, point-surjectivity or finite-test certificate is used. -/
theorem group_map_finite
    {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
    [IsAffine G.left] [IsAffine H.left] (f : G ⟶ H) [IsMonHom f]
    (hff : f.left.appTop.hom.FaithfullyFlat) (hK : IsFinite (GroupSchemeKernel.object f).hom) :
    IsFinite f.left := affine_finite_of_pair f hff (kernelPair_fst_finite f hK)

end LocalDensityMass.FiniteFaithfulTensor
