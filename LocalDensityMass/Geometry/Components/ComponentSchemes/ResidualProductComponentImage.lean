import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ResidualComponentDicksonPoints
import LocalDensityMass.Geometry.Residual.GeometricResidualSymmetryImage

/-! Supported symmetries cover the target component group.
Only component classes are generated here; full target point generation is not used. -/
noncomputable section
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance originalComponentImageSourceGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance originalComponentImageTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance originalComponentImageFactorGroup (j : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) := L.residualReducedQuadraticGroup D j
local instance originalComponentImageQuotientGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance originalComponentImagePhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
local instance originalComponentImageProjectionHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D

/-- Every supported symmetry has a whole-product lift. -/
theorem residualSupportedSymmetry_full_preimage (i : ℕ) :
    letI := L.residualModule D i
    ∀ (v : AlgebraicClosure κ ⊗[κ] L.Residual D i)
      (hv : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i) v ≠ 0),
      ∃ g : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.componentResidueObject D m,
        g ≫ L.residualProductMap D m hm =
          L.residualSymmetryPoint D i (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i := by
  letI := L.residualModule D i
  intro v hv
  obtain ⟨g,hown,hother⟩ := L.geometricResidualSymmetry_preimage D i m hm v hv
  refine ⟨g, ?_⟩
  apply (L.residualProductIsLimit D).hom_ext
  intro ⟨j⟩
  change (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
    (L.residualSymmetryPoint D i (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i) ≫
      L.residualProductProjection D j
  simp only [Category.assoc] at hown hother ⊢
  rw [L.residualSupportedFactor_projection]
  by_cases hij : i = j
  · subst j
    rw [L.residualSupportedFactorLeg_own D i,Category.comp_id]
    exact hown
  · have hleg : L.residualSupportedFactorLeg D i j = 1 := by simp [residualSupportedFactorLeg,hij]
    rw [hleg,MonObj.comp_one]
    exact (hother j (Ne.symm hij)).trans (L.residualReducedPointCoordinates_one D (K := AlgebraicClosure κ) j)

/-- Source images have every supported nonzero Dickson basis coordinate. -/
theorem exists_sourceResidualDicksonBasisPoint (i : ↑(L.evenResidualIndices D)) :
    ∃ g : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.componentResidueObject D m,
      ∀ j : ↑(L.evenResidualIndices D),
        L.residualDicksonCoordinates D (AlgebraicClosure κ) (g ≫ L.residualProductMap D m hm) j =
          if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  letI := L.residualModule D i.val
  obtain ⟨hp,he⟩ := (L.mem_evenResidualIndices D i.val).mp i.property
  obtain ⟨r,hr⟩ := L.exists_evenResidualStabilizerGeometry D (K := AlgebraicClosure κ) i.val he hp
  have hv : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i.val) r ≠ 0 :=
    hr.norm.symm ▸ one_ne_zero
  obtain ⟨g,hg⟩ := L.residualSupportedSymmetry_full_preimage D m hm i.val r hv
  refine ⟨g, ?_⟩
  intro j
  rw [hg]
  exact L.residualDicksonCoordinates_supported_symmetry D i r hv j

/-- Ordered multiplication of lifts realizes every Dickson family. -/
theorem residualProductDickson_coordinates_surjective : Function.Surjective
    ((L.residualDicksonCoordinates D (AlgebraicClosure κ)).comp
      (L.residualProductPointHom D m hm
        (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)))) := by
  classical
  choose p hp using L.exists_sourceResidualDicksonBasisPoint D m hm
  let δ := (L.residualDicksonCoordinates D (AlgebraicClosure κ)).comp
    (L.residualProductPointHom D m hm
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)))
  intro ε
  let f := fun i : ↑(L.evenResidualIndices D) => if ε i = 1 then 1 else p i
  let l := (Finset.univ.toList : List ↑(L.evenResidualIndices D))
  refine ⟨(l.map f).prod, ?_⟩
  funext j
  have hmap : δ ((l.map f).prod) j = (l.map (fun i => δ (f i) j)).prod := by
    let ρ : (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
        L.componentResidueObject D m) →* Multiplicative (ZMod 2) := {
      toFun p := δ p j
      map_one' := congrFun δ.map_one j
      map_mul' p q := congrFun (δ.map_mul p q) j }
    change ρ ((l.map f).prod) = _
    rw [map_list_prod,List.map_map]
    rfl
  change δ ((l.map f).prod) j = _
  rw [hmap]
  have hs : (l.map (fun i => δ (f i) j)).prod = δ (f j) j := by
    apply OrderedSupport.prod_single l (Finset.nodup_toList _) _ j (by simp [l])
    intro i _ hij
    dsimp only [f]
    split_ifs
    · exact congrFun δ.map_one j
    · exact (hp i j).trans (if_neg (Ne.symm hij))
  rw [hs]
  dsimp only [f]
  split_ifs with hj
  · exact (congrFun δ.map_one j).trans hj.symm
  · have htwo : ∀ b : Multiplicative (ZMod 2), b = 1 ∨ b = Multiplicative.ofAdd (1 : ZMod 2) := by decide
    exact ((hp j j).trans (if_pos rfl)).trans ((htwo (ε j)).resolve_left hj).symm

/-- The source meets every geometric target component.
This asserts only surjectivity onto the component quotient point group. -/
theorem residualProduct_component_projection_points_surjective : Function.Surjective
    (GroupSchemeKernel.pointHom
      (L.residualProductMap D m hm ≫ L.residualComponentProjection D)
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))) := by
  intro c
  obtain ⟨g,hg⟩ := L.residualProductDickson_coordinates_surjective D m hm
    (L.residualComponentDicksonPointHom D c)
  refine ⟨g, ?_⟩
  apply L.residualComponentDicksonPointHom_injective D
  change L.residualComponentDicksonPointHom D
    (g ≫ L.residualProductMap D m hm ≫ L.residualComponentProjection D) = _
  rw [← Category.assoc,L.residualComponentDicksonPointHom_projection D]
  exact hg

end LocalDensityMass.BasedLattice
