import LocalDensityMass.Geometry.Components.ComponentSchemes.ResidualComponentTangentSpan
import LocalDensityMass.Geometry.Residual.ResidualProduct

/-! First-order identity fibres of the same product morphism.
These are dual-number tangent lifts, not arbitrary-test point lifts. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass

/-- The fixed action is the given entire augmentation followed by the constant lift. -/
private def dualAugmentationIdealEquiv {k R K : Type u}
    [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra k K]
    (e : R →ₐ[k] K) :
    letI : Algebra R K := e.toAlgebra
    letI : Algebra R (DualNumber K) := ((inlAlgHom k K K).comp e).toAlgebra
    letI : SMul R (DualNumber K) := Algebra.toSMul
    letI : Module R (DualNumber K) := Algebra.toModule
    DualNumberTangent.ideal K ≃ₗ[R] K := by
  letI : Algebra R K := e.toAlgebra
  letI : Algebra R (DualNumber K) := ((inlAlgHom k K K).comp e).toAlgebra
  letI : SMul R (DualNumber K) := Algebra.toSMul
  letI : Module R (DualNumber K) := Algebra.toModule
  refine { (DualNumberTangent.idealLinearEquiv K).toEquiv with
    map_add' := fun _ _ => rfl
    map_smul' := ?_ }
  intro r z
  change (inl (e r) * z.val).snd = e r * z.val.snd
  simp [DualNumber.snd_mul]

/-- Square-zero lift with the same fixed augmentation action. -/
private def dualCoordinatesOfDerivation {k R K : Type u}
    [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra k K]
    (e : R →ₐ[k] K) :
    letI : Algebra R K := e.toAlgebra
    Derivation k R K → R →ₐ[k] DualNumber K := by
  letI : Algebra R K := e.toAlgebra
  letI : IsScalarTower k R K :=
    IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  let ed := (inlAlgHom k K K).comp e
  letI : Algebra R (DualNumber K) := ed.toAlgebra
  letI : SMul R (DualNumber K) := Algebra.toSMul
  letI : Module R (DualNumber K) := Algebra.toModule
  letI : IsScalarTower k R (DualNumber K) :=
    IsScalarTower.of_algebraMap_eq fun a => (ed.commutes a).symm
  intro d
  exact liftOfDerivationToSquareZero (DualNumberTangent.ideal K)
    (DualNumberTangent.ideal_square K) ((dualAugmentationIdealEquiv e).symm.compDer d)

private theorem dualCoordinatesOfDerivation_fst {k R K : Type u}
    [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra k K]
    (e : R →ₐ[k] K) :
    letI : Algebra R K := e.toAlgebra
    ∀ d : Derivation k R K, (fstHom k K K).comp (dualCoordinatesOfDerivation e d) = e := by
  letI : Algebra R K := e.toAlgebra
  intro d
  apply AlgHom.ext
  intro r
  change (inr (d r) + inl (e r) : DualNumber K).fst = e r
  exact zero_add (e r)

private theorem dualCoordinatesOfDerivation_snd {k R K : Type u}
    [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra k K]
    (e : R →ₐ[k] K) :
    letI : Algebra R K := e.toAlgebra
    ∀ (d : Derivation k R K) (r : R), (dualCoordinatesOfDerivation e d r).snd = d r := by
  letI : Algebra R K := e.toAlgebra
  intro d r
  change (inr (d r) + inl (e r) : DualNumber K).snd = d r
  exact add_zero _

/-- Epsilon extraction of a whole coordinate map reducing to the fixed counit. -/
private def derivationOfDualCoordinates {k R K : Type u}
    [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra k K]
    (e : R →ₐ[k] K) (f : R →ₐ[k] DualNumber K)
    (hf : (fstHom k K K).comp f = e) :
    letI : Algebra R K := e.toAlgebra
    Derivation k R K := by
  letI : Algebra R K := e.toAlgebra
  letI : IsScalarTower k R K :=
    IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  let ed := (inlAlgHom k K K).comp e
  letI : Algebra R (DualNumber K) := ed.toAlgebra
  letI : SMul R (DualNumber K) := Algebra.toSMul
  letI : Module R (DualNumber K) := Algebra.toModule
  letI : IsScalarTower k R (DualNumber K) :=
    IsScalarTower.of_algebraMap_eq fun a => (ed.commutes a).symm
  let d : Derivation k R (DualNumberTangent.ideal K) :=
    derivationToSquareZeroOfLift (DualNumberTangent.ideal K)
      (DualNumberTangent.ideal_square K) f (by
        apply AlgHom.ext
        intro r
        apply Ideal.Quotient.eq.mpr
        change (f r - ed r).fst = 0
        exact sub_eq_zero.mpr (AlgHom.congr_fun hf r))
  exact (dualAugmentationIdealEquiv e).compDer d

private theorem derivationOfDualCoordinates_snd {k R K : Type u}
    [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra k K]
    (e : R →ₐ[k] K) (f : R →ₐ[k] DualNumber K)
    (hf : (fstHom k K K).comp f = e) :
    letI : Algebra R K := e.toAlgebra
    ∀ r, derivationOfDualCoordinates e f hf r = (f r).snd := by
  letI : Algebra R K := e.toAlgebra
  intro r
  change (f r).snd - 0 = (f r).snd
  exact sub_zero _

namespace BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [PerfectField K] [Infinite K]

/-- Every identity dual tangent of H has a identity dual tangent.
The same product, projection maps and whole phi remain. -/
theorem residualProduct_identityDual_preimage :
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    ∀ p : AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶ L.residualProductTarget D,
      AffineEtaleReduction.affineMap (fstHom κ K K) ≫ p = 1 →
      ∃ q : AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶
          Over.mk (L.componentResidueProjection D m),
        AffineEtaleReduction.affineMap (fstHom κ K K) ≫ q = 1 ∧
        q ≫ L.residualProductMap D m hm = p := by
  classical
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ i : ℕ, GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    fun i => L.residualReducedQuadraticGroup D i
  letI : ∀ i : ℕ, Module κ (L.Residual D i) := fun i => L.residualModule D i
  letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
  let eG := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  let eH (i : ℕ) : L.residualReducedQuadraticRing D i →ₐ[κ] K := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
  letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
  letI : ∀ i : ℕ, Algebra (L.residualReducedQuadraticRing D i) K := fun i => (eH i).toAlgebra
  intro p hp
  let π (i : ℕ) : L.residualProductTarget D ⟶
      AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i) :=
    L.residualProductProjection D i
  let f (i : ℕ) : L.residualReducedQuadraticRing D i →ₐ[κ] DualNumber K :=
    AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D i) (p ≫ π i)
  have hf (i : ℕ) : (fstHom κ K K).comp (f i) = eH i := by
    letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
      L.residualReducedQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    letI : IsMonHom (π i) := L.residualProductProjection_isMonHom D i
    have he : AffineEtaleReduction.affineMap (fstHom κ K K) ≫ (p ≫ π i) = 1 :=
      (Category.assoc (AffineEtaleReduction.affineMap (fstHom κ K K)) p (π i)).symm.trans
        ((congrArg (fun z : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D =>
          z ≫ π i) hp).trans (MonObj.one_comp (π i)))
    calc
      _ = AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D i)
          (AffineEtaleReduction.affineMap (fstHom κ K K) ≫
            (p ≫ π i)) :=
        (AffineEtaleReduction.coordinates_comp (A := κ) (T := DualNumber K) (U := K)
          (L.residualReducedQuadraticRing D i) (fstHom κ K K)
          (p ≫ π i)).symm
      _ = AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D i)
          (1 : AffineEtaleReduction.affine (A := κ) K ⟶
            AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) := by
        exact congrArg (AffineEtaleReduction.coordinates (A := κ) (T := K)
          (L.residualReducedQuadraticRing D i)) he
      _ = _ := AffineEtaleReduction.coordinates_one (A := κ) (T := K)
        (L.residualReducedQuadraticRing D i)
  let δ (i : ℕ) : Derivation κ (L.residualReducedQuadraticRing D i) K := derivationOfDualCoordinates (eH i) (f i) (hf i)
  choose d hd hz using fun i : ↑(L.residualIndices D) =>
    L.residualComponentTangent_preimage D i.val i.property K m hm (δ i.val)
  let dG := ∑ i : ↑(L.residualIndices D), d i
  have hδ (j : ↑(L.residualIndices D)) :
      L.residualProductComponentDerivationMap D m hm j.val K dG = δ j.val := by
    change L.residualProductComponentDerivationMap D m hm j.val K (∑ i, d i) = _
    rw [map_sum]
    rw [Finset.sum_eq_single j]
    · exact hd j
    · intro i _ hij
      exact hz i j.val (fun h => hij (Subtype.ext h))
    · exact fun h => (h (Finset.mem_univ j)).elim
  let g : L.componentResidueRing D m →ₐ[κ] DualNumber K :=
    dualCoordinatesOfDerivation eG dG
  let q : AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶
      Over.mk (L.componentResidueProjection D m) := AffineEtaleReduction.affineMap g
  refine ⟨q, ?_, ?_⟩
  · have hu : AffineEtaleReduction.affineMap eG =
        (1 : AffineEtaleReduction.affine (A := κ) K ⟶
          AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      (congrArg (fun e : L.componentResidueRing D m →ₐ[κ] K =>
        AffineEtaleReduction.affineMap e)
        (AffineEtaleReduction.coordinates_one (A := κ) (T := K)
          (L.componentResidueRing D m))).symm.trans
        (AffineEtaleReduction.affineMap_coordinates (A := κ) (T := K)
          (L.componentResidueRing D m) 1)
    exact (AffineEtaleReduction.affineMap_comp g (fstHom κ K K)).symm.trans
      ((congrArg (fun e : L.componentResidueRing D m →ₐ[κ] K =>
        AffineEtaleReduction.affineMap e) (dualCoordinatesOfDerivation_fst eG dG)).trans hu)
  · apply (L.residualProductIsLimit D).hom_ext
    intro z
    let j : ℕ := z.as
    change (q ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
      p ≫ L.residualProductProjection D j
    by_cases hj : j ∈ L.residualIndices D
    · have hcoords : g.comp (L.residueReducedQuadraticCoordinates D m hm j) = f j := by
        apply AlgHom.ext
        intro r
        apply TrivSqZeroExt.ext
        · have hG := AlgHom.congr_fun (dualCoordinatesOfDerivation_fst eG dG)
            (L.residueReducedQuadraticCoordinates D m hm j r)
          have hH := AlgHom.congr_fun (hf j) r
          have he := congrArg (algebraMap κ K) (AlgHom.congr_fun
            (L.residueReducedQuadraticCoordinates_counit D m hm j) r)
          exact hG.trans (he.trans hH.symm)
        · calc
            _ = dG (L.residueReducedQuadraticCoordinates D m hm j r) :=
              dualCoordinatesOfDerivation_snd eG dG _
            _ = L.residualProductComponentDerivationMap D m hm j K dG r :=
              (L.residualProductComponentDerivationMap_apply D m hm j K r dG).symm
            _ = δ j r := congrArg (fun d : Derivation κ (L.residualReducedQuadraticRing D j) K => d r)
              (hδ ⟨j,hj⟩)
            _ = _ := derivationOfDualCoordinates_snd (eH j) (f j) (hf j) r
      have hcomponent : AffineEtaleReduction.affineMap g ≫
          AffineEtaleReduction.affineMap (L.residueReducedQuadraticCoordinates D m hm j) =
            p ≫ π j :=
        (AffineEtaleReduction.affineMap_comp
          (L.residueReducedQuadraticCoordinates D m hm j) g).symm.trans
          ((congrArg (fun e : L.residualReducedQuadraticRing D j →ₐ[κ] DualNumber K =>
            AffineEtaleReduction.affineMap e) hcoords).trans
            (AffineEtaleReduction.affineMap_coordinates (A := κ) (T := DualNumber K)
              (L.residualReducedQuadraticRing D j) (p ≫ π j)))
      have hmap : L.residueReducedQuadraticMap D m hm j =
          AffineEtaleReduction.affineMap (L.residueReducedQuadraticCoordinates D m hm j) := by
        apply Over.OverMorphism.ext
        rfl
      exact (Category.assoc q (L.residualProductMap D m hm)
        (L.residualProductProjection D j)).trans
          ((congrArg (fun a : Over.mk (L.componentResidueProjection D m) ⟶
              Over.mk (L.residualReducedQuadraticProjection D j) => q ≫ a)
            (L.residualProductMap_projection D m hm j)).trans
            ((congrArg (fun a : Over.mk (L.componentResidueProjection D m) ⟶
                Over.mk (L.residualReducedQuadraticProjection D j) => q ≫ a) hmap).trans hcomponent))
    · letI := L.residualReducedQuadraticTest_subsingleton D j hj
        (AffineEtaleReduction.affine (A := κ) (DualNumber K))
      exact Subsingleton.elim _ _

end BasedLattice
end LocalDensityMass
