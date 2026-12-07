import LocalDensityMass.Geometry.Residual.ResidualProductPointDualTangent
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupFiberNeighborhood

/-! Receiving dual-number fibres of the same scalar pullback.
This is the geometric tangent-fibre comparison, before any smoothness criterion. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass

private def scalarDualTestIso {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    (T : Type u) [CommRing T] [Algebra k T] [Algebra K T] [IsScalarTower k K T] :
    (Over.map (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj
      (AffineEtaleReduction.affine (A := K) T) ≅
      AffineEtaleReduction.affine (A := k) T :=
  Over.isoMk (Iso.refl _) (by
    change Spec.map (CommRingCat.ofHom (algebraMap k T)) =
      Spec.map (CommRingCat.ofHom (algebraMap K T)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact IsScalarTower.algebraMap_apply k K T a)

private theorem scalarDualTestIso_natural {k K T U : Type u}
    [CommRing k] [Field K] [CommRing T] [CommRing U]
    [Algebra k K] [Algebra k T] [Algebra k U] [Algebra K T] [Algebra K U]
    [IsScalarTower k K T] [IsScalarTower k K U] (f : T →ₐ[K] U) :
    (Over.map (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
        (AffineEtaleReduction.affineMap f) ≫ (scalarDualTestIso (k := k) (K := K) T).hom =
      (scalarDualTestIso (k := k) (K := K) U).hom ≫
        AffineEtaleReduction.affineMap (f.restrictScalars k) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ 𝟙 _ =
    𝟙 _ ≫ Spec.map (CommRingCat.ofHom (f.restrictScalars k).toRingHom)
  rw [Category.comp_id, Category.id_comp]
  rfl

private def scalarDualPointEquiv {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (T : Type u) [CommRing T] [Algebra k T] [Algebra K T] [IsScalarTower k K T] :
    (AffineEtaleReduction.affine (A := k) T ⟶ X) ≃
      (AffineEtaleReduction.affine (A := K) T ⟶
        (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj X) := by
  let e := (Over.mapPullbackAdj (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).homEquiv
    (AffineEtaleReduction.affine (A := K) T) X
  let i := scalarDualTestIso (k := k) (K := K) T
  refine
    { toFun := fun p => e (i.hom ≫ p)
      invFun := fun q => i.inv ≫ e.symm q
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    change i.inv ≫ e.symm (e (i.hom ≫ p)) = p
    rw [e.symm_apply_apply, ← Category.assoc, i.inv_hom_id, Category.id_comp]
  · intro q
    change e (i.hom ≫ (i.inv ≫ e.symm q)) = q
    rw [← Category.assoc, i.hom_inv_id, Category.id_comp, e.apply_symm_apply]

private theorem scalarDualPointEquiv_precomp {k K T U : Type u}
    [CommRing k] [Field K] [CommRing T] [CommRing U]
    [Algebra k K] [Algebra k T] [Algebra k U] [Algebra K T] [Algebra K U]
    [IsScalarTower k K T] [IsScalarTower k K U]
    (X : Over (NaiveOrthogonal.Base (A := k))) (f : T →ₐ[K] U)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ X) :
    scalarDualPointEquiv (K := K) X U
        (AffineEtaleReduction.affineMap (f.restrictScalars k) ≫ p) =
      AffineEtaleReduction.affineMap f ≫ scalarDualPointEquiv (K := K) X T p := by
  change (Over.mapPullbackAdj (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).homEquiv _ X
      ((scalarDualTestIso (k := k) (K := K) U).hom ≫
        (AffineEtaleReduction.affineMap (f.restrictScalars k) ≫ p)) = _
  rw [← Category.assoc, ← scalarDualTestIso_natural, Category.assoc]
  exact (Over.mapPullbackAdj (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).homEquiv_naturality_left
    (AffineEtaleReduction.affineMap f) ((scalarDualTestIso (k := k) (K := K) T).hom ≫ p)

private theorem scalarDualPointEquiv_postcomp {k K T : Type u}
    [CommRing k] [Field K] [CommRing T] [Algebra k K] [Algebra k T]
    [Algebra K T] [IsScalarTower k K T]
    {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ Y)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ X) :
    scalarDualPointEquiv (K := K) Y T (p ≫ f) =
      scalarDualPointEquiv (K := K) X T p ≫
        (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f := by
  change (Over.mapPullbackAdj (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).homEquiv _ Y
      ((scalarDualTestIso (k := k) (K := K) T).hom ≫ (p ≫ f)) = _
  rw [← Category.assoc]
  exact (Over.mapPullbackAdj (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).homEquiv_naturality_right
    ((scalarDualTestIso (k := k) (K := K) T).hom ≫ p) f

namespace BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [PerfectField K] [Infinite K]

/-- Geometric tangent fibres of the K-basechanged phi lift
at every source K-point. No field-point surjectivity premise or scheme section. -/
theorem residualProduct_geometricPointDual_preimage :
    let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    ∀ (x : AffineEtaleReduction.affine (A := K) K ⟶ B.obj (L.componentResidueObject D m))
      (p : AffineEtaleReduction.affine (A := K) (DualNumber K) ⟶ B.obj (L.residualProductTarget D)),
      AffineEtaleReduction.affineMap (fstHom K K K) ≫ p =
        x ≫ B.map (L.residualProductMap D m hm) →
      ∃ q : AffineEtaleReduction.affine (A := K) (DualNumber K) ⟶ B.obj (L.componentResidueObject D m),
        AffineEtaleReduction.affineMap (fstHom K K K) ≫ q = x ∧
        q ≫ B.map (L.residualProductMap D m hm) = p := by
  classical
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  let G := L.componentResidueObject D m
  let H := L.residualProductTarget D
  let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let f := L.residualProductMap D m hm
  let eG := scalarDualPointEquiv (K := K) G K
  let eGD := scalarDualPointEquiv (K := K) G (DualNumber K)
  let eH := scalarDualPointEquiv (K := K) H K
  let eHD := scalarDualPointEquiv (K := K) H (DualNumber K)
  have ha : (fstHom K K K).restrictScalars κ = fstHom κ K K :=
    AlgHom.ext (fun z => rfl)
  dsimp only
  intro x p hp
  let x0 := eG.symm x
  let p0 := eHD.symm p
  have h0 : AffineEtaleReduction.affineMap (fstHom κ K K) ≫ p0 = x0 ≫ f := by
    apply eH.injective
    calc
      _ = AffineEtaleReduction.affineMap (fstHom K K K) ≫ eHD p0 := by
        simpa only [ha] using scalarDualPointEquiv_precomp H (fstHom K K K) p0
      _ = AffineEtaleReduction.affineMap (fstHom K K K) ≫ p := by rw [eHD.apply_symm_apply]
      _ = x ≫ B.map f := hp
      _ = eH (x0 ≫ f) := by
        rw [scalarDualPointEquiv_postcomp]
        rw [eG.apply_symm_apply]
  obtain ⟨q0,hq0,hf0⟩ := L.residualProduct_pointDual_preimage D m hm K x0 p0 h0
  refine ⟨eGD q0, ?_, ?_⟩
  · calc
      _ = eG (AffineEtaleReduction.affineMap (fstHom κ K K) ≫ q0) := by
        symm
        simpa only [ha] using scalarDualPointEquiv_precomp G (fstHom K K K) q0
      _ = eG x0 := congrArg eG hq0
      _ = x := eG.apply_symm_apply x
  · calc
      _ = eHD (q0 ≫ f) := (scalarDualPointEquiv_postcomp f q0).symm
      _ = eHD p0 := congrArg eHD hf0
      _ = p := eHD.apply_symm_apply p

end BasedLattice
end LocalDensityMass
