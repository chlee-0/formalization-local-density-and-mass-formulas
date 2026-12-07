import LocalDensityMass.Geometry.Smoothening.SmootheningGroup

/-! Generic algebra/scheme comparisons of the same smoothening.
Existing initial flat-closure/FIRST/chain tensor equivalences compose, preserving
all naive coefficients, comparison and fraction scalars. Both pullback
projection laws refer to these maps, not a generic-fibre certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
namespace LocalDensityMass.GenericFiberCompatibility
universe v
/-- Whole categorical projection composition, used only with the proved maps. -/
theorem composite_projection {C : Type v} [Category C] {W X Y Z T : C}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (p : Z ⟶ T)
    (q : Y ⟶ T) (r : X ⟶ T) (t : W ⟶ T)
    (hc : c ≫ p = q) (hb : b ≫ q = r) (ha : a ≫ r = t) :
    (a ≫ b ≫ c) ≫ p = t := by
  simp only [Category.assoc, hc, hb, ha]
end LocalDensityMass.GenericFiberCompatibility

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal NaiveOrthogonal.FlatGroup.EtaleReduction AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- The naive→closure→FIRST→chain generic ring equivalence. -/
def geometricDilatationSource_genericRingEquiv (m : ℕ) :
    NaiveOrthogonal.Ring L.gram ⊗[A] F ≃+*
      (L.geometricDilatationStage D m).carrier ⊗[A] F := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (NaiveOrthogonal.flatClosureGenericRingEquiv L.gram F).trans
    ((FullDilatation.genericRingEquiv L.gram F κ (AlgebraicClosure κ)
      D.uniformizer D.uniformizer_irreducible.ne_zero).trans
      (Chain.genericRingEquiv F κ (AlgebraicClosure κ) D.reduction_surjective
        D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
        (L.geometricDilatationStage D 0) m))

/-- Every generic tensor coordinate is the same integral comparison. -/
theorem geometricDilatationSource_genericRingEquiv_tmul (m : ℕ)
    (r : NaiveOrthogonal.Ring L.gram) (f : F) :
    L.geometricDilatationSource_genericRingEquiv D m (r ⊗ₜ[A] f) =
      L.geometricDilatationSourceCoordinateMap D m r ⊗ₜ[A] f := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e0 : NaiveOrthogonal.Ring L.gram ⊗[A] F ≃+*
      FlatGroup.CoordinateRing L.gram F ⊗[A] F :=
    NaiveOrthogonal.flatClosureGenericRingEquiv L.gram F
  let e1 : FlatGroup.CoordinateRing L.gram F ⊗[A] F ≃+*
      (L.geometricDilatationStage D 0).carrier ⊗[A] F :=
    FullDilatation.genericRingEquiv L.gram F κ (AlgebraicClosure κ)
      D.uniformizer D.uniformizer_irreducible.ne_zero
  let e2 : (L.geometricDilatationStage D 0).carrier ⊗[A] F ≃+*
      (L.geometricDilatationStage D m).carrier ⊗[A] F :=
    Chain.genericRingEquiv F κ (AlgebraicClosure κ) D.reduction_surjective
      D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
      (L.geometricDilatationStage D 0) m
  have h0 : e0 (r ⊗ₜ[A] f) = FlatGroup.quotient L.gram F r ⊗ₜ[A] f :=
    NaiveOrthogonal.flatClosureGenericRingEquiv_tmul L.gram F r f
  have h1 : e1 (FlatGroup.quotient L.gram F r ⊗ₜ[A] f) =
      L.geometricDilatationFirstCoordinateMap D (FlatGroup.quotient L.gram F r) ⊗ₜ[A] f :=
    FullDilatation.genericRingEquiv_tmul L.gram F κ (AlgebraicClosure κ)
      D.uniformizer D.uniformizer_irreducible.ne_zero _ f
  have h2 : e2 (L.geometricDilatationFirstCoordinateMap D (FlatGroup.quotient L.gram F r) ⊗ₜ[A] f) =
      L.geometricDilatationSourceCoordinateMap D m r ⊗ₜ[A] f :=
    Chain.genericRingEquiv_tmul F κ (AlgebraicClosure κ) D.reduction_surjective
      D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
      (L.geometricDilatationStage D 0) m _ f
  have he : e2 (e1 (e0 (r ⊗ₜ[A] f))) =
      L.geometricDilatationSourceCoordinateMap D m r ⊗ₜ[A] f :=
    (congrArg (fun x => e2 (e1 x)) h0).trans ((congrArg e2 h1).trans h2)
  exact he

/-- Same generic equivalence preserves the right F-algebra structure. -/
def geometricDilatationSource_genericAlgebraEquiv (m : ℕ) :
    letI : Algebra F (NaiveOrthogonal.Ring L.gram ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra F ((L.geometricDilatationStage D m).carrier ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    NaiveOrthogonal.Ring L.gram ⊗[A] F ≃ₐ[F] (L.geometricDilatationStage D m).carrier ⊗[A] F := by
  letI : Algebra F (NaiveOrthogonal.Ring L.gram ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra F ((L.geometricDilatationStage D m).carrier ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  exact {
    __ := L.geometricDilatationSource_genericRingEquiv D m
    commutes' := fun f => by
      change L.geometricDilatationSource_genericRingEquiv D m (1 ⊗ₜ[A] f) = 1 ⊗ₜ[A] f
      rw [geometricDilatationSource_genericRingEquiv_tmul, map_one] }

/-- Fraction-field Spec pullbacks are isomorphic along the same map. -/
def geometricDilatationSource_genericSchemeIso (m : ℕ) :
    pullback (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≅
    pullback (projection L.gram) (Spec.map (CommRingCat.ofHom (algebraMap A F))) :=
  pullbackSpecIso A (L.geometricDilatationStage D m).carrier F ≪≫
    Scheme.Spec.mapIso (L.geometricDilatationSource_genericRingEquiv D m).toCommRingCatIso.op ≪≫
    (pullbackSpecIso A (NaiveOrthogonal.Ring L.gram) F).symm

/-- The entire generic square retains the literal fraction-field projection. -/
theorem geometricDilatationSource_genericSchemeIso_hom_snd (m : ℕ) :
    (L.geometricDilatationSource_genericSchemeIso D m).hom ≫
      pullback.snd (projection L.gram) (Spec.map (CommRingCat.ofHom (algebraMap A F))) =
    pullback.snd (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) := by
  let e : NaiveOrthogonal.Ring L.gram ⊗[A] F ≃+*
      (L.geometricDilatationStage D m).carrier ⊗[A] F :=
    L.geometricDilatationSource_genericRingEquiv D m
  let i := pullbackSpecIso A (L.geometricDilatationStage D m).carrier F
  let j := pullbackSpecIso A (NaiveOrthogonal.Ring L.gram) F
  let er : CommRingCat.of (NaiveOrthogonal.Ring L.gram ⊗[A] F) ⟶
      CommRingCat.of ((L.geometricDilatationStage D m).carrier ⊗[A] F) :=
    CommRingCat.ofHom e.toRingHom
  let b := Spec.map er
  have hh : (L.geometricDilatationSource_genericSchemeIso D m).hom = i.hom ≫ b ≫ j.inv := rfl
  have he : CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      F →ₐ[A] NaiveOrthogonal.Ring L.gram ⊗[A] F).toRingHom ≫
      er =
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      F →ₐ[A] (L.geometricDilatationStage D m).carrier ⊗[A] F).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro f
    change L.geometricDilatationSource_genericRingEquiv D m (1 ⊗ₜ[A] f) = 1 ⊗ₜ[A] f
    rw [geometricDilatationSource_genericRingEquiv_tmul, map_one]
  let rN : CommRingCat.of F ⟶ CommRingCat.of (NaiveOrthogonal.Ring L.gram ⊗[A] F) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      F →ₐ[A] NaiveOrthogonal.Ring L.gram ⊗[A] F).toRingHom
  let rS : CommRingCat.of F ⟶ CommRingCat.of ((L.geometricDilatationStage D m).carrier ⊗[A] F) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      F →ₐ[A] (L.geometricDilatationStage D m).carrier ⊗[A] F).toRingHom
  have hb : b ≫ Spec.map rN = Spec.map rS :=
    (Spec.map_comp rN er).symm.trans
      (congrArg (fun f => Spec.map f) he)
  have hp := GenericFiberCompatibility.composite_projection i.hom b j.inv
    (pullback.snd (projection L.gram) (Spec.map (CommRingCat.ofHom (algebraMap A F))))
    (Spec.map rN) (Spec.map rS)
    (pullback.snd (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F))))
    (pullbackSpecIso_inv_snd A (NaiveOrthogonal.Ring L.gram) F) hb
    (pullbackSpecIso_hom_snd A (L.geometricDilatationStage D m).carrier F)
  exact (congrArg (fun f => f ≫ pullback.snd (projection L.gram)
    (Spec.map (CommRingCat.ofHom (algebraMap A F)))) hh).trans hp

/-- The other projection is the same-h naive comparison. -/
theorem geometricDilatationSource_genericSchemeIso_hom_fst (m : ℕ) :
    (L.geometricDilatationSource_genericSchemeIso D m).hom ≫
      pullback.fst (projection L.gram) (Spec.map (CommRingCat.ofHom (algebraMap A F))) =
    pullback.fst (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≫
        (L.geometricDilatationSourceComparisonOver D m).left := by
  let e : NaiveOrthogonal.Ring L.gram ⊗[A] F ≃+*
      (L.geometricDilatationStage D m).carrier ⊗[A] F :=
    L.geometricDilatationSource_genericRingEquiv D m
  let i := pullbackSpecIso A (L.geometricDilatationStage D m).carrier F
  let j := pullbackSpecIso A (NaiveOrthogonal.Ring L.gram) F
  let er : CommRingCat.of (NaiveOrthogonal.Ring L.gram ⊗[A] F) ⟶
      CommRingCat.of ((L.geometricDilatationStage D m).carrier ⊗[A] F) :=
    CommRingCat.ofHom e.toRingHom
  let b := Spec.map er
  have hh : (L.geometricDilatationSource_genericSchemeIso D m).hom = i.hom ≫ b ≫ j.inv := rfl
  have he : CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      NaiveOrthogonal.Ring L.gram →ₐ[A] NaiveOrthogonal.Ring L.gram ⊗[A] F).toRingHom ≫
      er =
    CommRingCat.ofHom (L.geometricDilatationSourceCoordinateMap D m).toRingHom ≫
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
        (L.geometricDilatationStage D m).carrier →ₐ[A]
          (L.geometricDilatationStage D m).carrier ⊗[A] F).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact L.geometricDilatationSource_genericRingEquiv_tmul D m r 1
  let rN : CommRingCat.of (NaiveOrthogonal.Ring L.gram) ⟶
      CommRingCat.of (NaiveOrthogonal.Ring L.gram ⊗[A] F) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      NaiveOrthogonal.Ring L.gram →ₐ[A] NaiveOrthogonal.Ring L.gram ⊗[A] F).toRingHom
  let rS : CommRingCat.of (L.geometricDilatationStage D m).carrier ⟶
      CommRingCat.of ((L.geometricDilatationStage D m).carrier ⊗[A] F) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      (L.geometricDilatationStage D m).carrier →ₐ[A]
        (L.geometricDilatationStage D m).carrier ⊗[A] F).toRingHom
  let c : CommRingCat.of (NaiveOrthogonal.Ring L.gram) ⟶
      CommRingCat.of (L.geometricDilatationStage D m).carrier :=
    CommRingCat.ofHom (L.geometricDilatationSourceCoordinateMap D m).toRingHom
  have hb : b ≫ Spec.map rN = Spec.map rS ≫ (L.geometricDilatationSourceComparisonOver D m).left :=
    (Spec.map_comp rN er).symm.trans
      ((congrArg (fun f => Spec.map f) he).trans (Spec.map_comp c rS))
  have ha : i.hom ≫ (Spec.map rS ≫ (L.geometricDilatationSourceComparisonOver D m).left) =
      pullback.fst (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≫
          (L.geometricDilatationSourceComparisonOver D m).left :=
    (Category.assoc i.hom (Spec.map rS) (L.geometricDilatationSourceComparisonOver D m).left).symm.trans
      (congrArg (fun f => f ≫ (L.geometricDilatationSourceComparisonOver D m).left)
        (pullbackSpecIso_hom_fst A (L.geometricDilatationStage D m).carrier F))
  have hp := GenericFiberCompatibility.composite_projection i.hom b j.inv
    (pullback.fst (projection L.gram) (Spec.map (CommRingCat.ofHom (algebraMap A F))))
    (Spec.map rN) (Spec.map rS ≫ (L.geometricDilatationSourceComparisonOver D m).left) _
    (pullbackSpecIso_inv_fst A (NaiveOrthogonal.Ring L.gram) F) hb ha
  exact (congrArg (fun f => f ≫ pullback.fst (projection L.gram)
    (Spec.map (CommRingCat.ofHom (algebraMap A F)))) hh).trans hp

/-- Same full generic comparison lives over Spec F, preserving its base. -/
def geometricDilatationSource_genericFiberOverIso (m : ℕ) :
    Over.mk (pullback.snd (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) ≅
    Over.mk (pullback.snd (projection L.gram) (Spec.map (CommRingCat.ofHom (algebraMap A F)))) :=
  Over.isoMk (L.geometricDilatationSource_genericSchemeIso D m)
    (L.geometricDilatationSource_genericSchemeIso_hom_snd D m)

/-- The constructed generic Over-isomorphism is EXACTLY the base-change
of the comparison, retaining both projections. -/
theorem geometricDilatationSource_genericFiberOverIso_hom (m : ℕ) :
    (L.geometricDilatationSource_genericFiberOverIso D m).hom =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A F)))).map
        (L.geometricDilatationSourceComparisonOver D m) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap A F))
  let g : affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
      Over.mk (projection L.gram) := L.geometricDilatationSourceComparisonOver D m
  have hfst : ((Over.pullback b).map g).left ≫ pullback.fst (projection L.gram) b =
      pullback.fst (affine (A := A) (L.geometricDilatationStage D m).carrier).hom b ≫ g.left := by
    simp only [Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hsnd : ((Over.pullback b).map g).left ≫ pullback.snd (projection L.gram) b =
      pullback.snd (affine (A := A) (L.geometricDilatationStage D m).carrier).hom b := by
    simp only [Over.pullback_map_left]
    exact pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (L.geometricDilatationSource_genericSchemeIso_hom_fst D m).trans hfst.symm
  · exact (L.geometricDilatationSource_genericSchemeIso_hom_snd D m).trans hsnd.symm

/-- The fraction-field pullback comparison is an isomorphism, without
an independently supplied generic-fibre certificate. -/
theorem geometricDilatationSource_genericComparison_isIso (m : ℕ) :
    IsIso ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A F)))).map
      (L.geometricDilatationSourceComparisonOver D m)) := by
  rw [← geometricDilatationSource_genericFiberOverIso_hom]
  infer_instance

/-- The generic pullback comparison preserves the pulled-back retained
source and naive group laws, hence the previous isomorphism is a group map. -/
theorem geometricDilatationSource_genericComparison_isMonHom (m : ℕ) :
    letI := NaiveOrthogonal.groupObject L.gram
    letI : GrpObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A F)))).obj
      (affine (A := A) (L.geometricDilatationStage D m).carrier)) :=
      Functor.grpObjObj (F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A F))))
    letI : GrpObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A F)))).obj
      (Over.mk (projection L.gram))) :=
      Functor.grpObjObj (F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A F))))
    IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A F)))).map
      (L.geometricDilatationSourceComparisonOver D m)) := by
  letI := NaiveOrthogonal.groupObject L.gram
  letI := L.geometricDilatationSourceComparison_isMonHom D m
  infer_instance

end LocalDensityMass.BasedLattice
