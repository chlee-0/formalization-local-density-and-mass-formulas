import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ResidualDicksonKernel

/-! The residual component point group has factorwise
Dickson coordinates. These are on the quotient, with the full source
triangle. An residue field scheme product identification is a separate step. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance dicksonPointsFactor (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
local instance dicksonPointsProduct : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance dicksonPointsComponent : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance dicksonPointsProjectionHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D
local instance dicksonPointsHAffine : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance dicksonPointsHFT : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
local instance dicksonPointsPiHFinite : IsFinite (L.residualComponentObject D).hom := (L.residualComponentObject_geometry D).1
local instance dicksonPointsPiHAffine : IsAffine (L.residualComponentObject D).left := ComponentAffine.finiteScheme_isAffine _

/-- Component projection has closure-field point lifts, from its
proved scheme-surjectivity and finite-type geometry. -/
theorem residualComponentProjection_closure_points_surjective : Function.Surjective
    (GroupSchemeKernel.pointHom (L.residualComponentProjection D)
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))) := by
  letI := L.residualComponentProjection_surjective D
  exact AffineGeometricFinite.closure_points_surjective (L.residualComponentProjection D)

/-- Point group map on the same component quotient. Its
coordinates are descended through the projection and exact H0 kernel,
not defined by interpolation of component labels. -/
def residualComponentDicksonPointHom :
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualComponentObject D) →*
      ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) := by
  let π := GroupSchemeKernel.pointHom (L.residualComponentProjection D)
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))
  refine MonoidHom.liftOfSurjective π (L.residualComponentProjection_closure_points_surjective D)
    ⟨L.residualDicksonCoordinates D (AlgebraicClosure κ),?_⟩
  intro p hp
  exact (L.residualDicksonCoordinates_kernel_iff D p).mp hp

/-- Entire source-point triangle for each coordinate. -/
theorem residualComponentDicksonPointHom_projection
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D) :
    L.residualComponentDicksonPointHom D (p ≫ L.residualComponentProjection D) =
      L.residualDicksonCoordinates D (AlgebraicClosure κ) p := by
  change L.residualComponentDicksonPointHom D
    ((GroupSchemeKernel.pointHom (L.residualComponentProjection D)
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))) p) = _
  simp only [residualComponentDicksonPointHom,MonoidHom.liftOfSurjective,
    MonoidHom.liftOfRightInverse_comp_apply]

/-- The finite family of rank coordinates detects entire
canonical-closure component points. -/
theorem residualComponentDicksonPointHom_injective : Function.Injective (L.residualComponentDicksonPointHom D) := by
  have hk (a : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualComponentObject D)
      (ha : L.residualComponentDicksonPointHom D a = 1) : a = 1 := by
    obtain ⟨p,hp⟩ := L.residualComponentProjection_closure_points_surjective D a
    change p ≫ L.residualComponentProjection D = a at hp
    rw [← hp,L.residualComponentDicksonPointHom_projection D] at ha
    exact hp.symm.trans ((L.residualDicksonCoordinates_kernel_iff D p).mpr ha)
  intro a b h
  apply inv_mul_eq_one.mp
  apply hk
  rw [map_mul,map_inv,h,inv_mul_cancel]

/-- Each supported even symmetry has the exact own/all-other rank
coordinates, on same factor and product point groups. -/
theorem residualDicksonCoordinates_supported_symmetry
    (i : ↑(L.evenResidualIndices D)) :
    letI := L.residualModule D i.val
    ∀ (v : AlgebraicClosure κ ⊗[κ] L.Residual D i.val)
      (hv : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i.val) v ≠ 0)
      (j : ↑(L.evenResidualIndices D)),
      L.residualDicksonCoordinates D (AlgebraicClosure κ)
        (L.residualSymmetryPoint D i.val (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i.val) j =
          if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  classical
  letI := L.residualModule D i.val
  intro v hv j
  by_cases hji : j = i
  · subst j
    rw [if_pos rfl]
    change L.residualEvenDicksonPointHom D i.val ((L.mem_evenResidualIndices D i.val).mp i.property).2 (AlgebraicClosure κ)
      ((L.residualSymmetryPoint D i.val (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i.val) ≫ L.residualProductProjection D i.val) = _
    rw [Category.assoc,L.residualSupportedFactor_projection D i.val i.val,
      L.residualSupportedFactorLeg_own D i.val,Category.comp_id]
    exact L.residualEvenDicksonPointHom_symmetry D i.val _ _ v hv
  · rw [if_neg hji]
    change L.residualEvenDicksonPointHom D j.val ((L.mem_evenResidualIndices D j.val).mp j.property).2 (AlgebraicClosure κ)
      ((L.residualSymmetryPoint D i.val (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i.val) ≫ L.residualProductProjection D j.val) = _
    rw [Category.assoc,L.residualSupportedFactor_projection]
    have hij : i.val ≠ j.val := by intro h; exact hji (Subtype.ext h.symm)
    have hleg : L.residualSupportedFactorLeg D i.val j.val = 1 := by simp [residualSupportedFactorLeg,hij]
    rw [hleg,MonObj.comp_one,map_one]

/-- positive-even geometry constructs supported coordinate basis
points. No directions or component-label basis is supplied. -/
theorem exists_residualDicksonBasisPoint (i : ↑(L.evenResidualIndices D)) :
    ∃ p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D,
      ∀ j : ↑(L.evenResidualIndices D), L.residualDicksonCoordinates D (AlgebraicClosure κ) p j =
        if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  letI := L.residualModule D i.val
  obtain ⟨hp,he⟩ := (L.mem_evenResidualIndices D i.val).mp i.property
  obtain ⟨r,hr⟩ := L.exists_evenResidualStabilizerGeometry D (K := AlgebraicClosure κ) i.val he hp
  have hv : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i.val) r ≠ 0 :=
    hr.norm.symm ▸ one_ne_zero
  exact ⟨L.residualSymmetryPoint D i.val (AlgebraicClosure κ) r hv ≫ L.residualSupportedFactor D i.val,
    L.residualDicksonCoordinates_supported_symmetry D i r hv⟩

/-- Ordered supported points realize every finite rank-coordinate
family. Empty even support gives the unit point. -/
theorem residualDicksonCoordinates_surjective : Function.Surjective
    (L.residualDicksonCoordinates D (AlgebraicClosure κ)) := by
  classical
  choose p hp using L.exists_residualDicksonBasisPoint D
  intro ε
  let f := fun i : ↑(L.evenResidualIndices D) => if ε i = 1 then 1 else p i
  let l := (Finset.univ.toList : List ↑(L.evenResidualIndices D))
  let δ := L.residualDicksonCoordinates D (AlgebraicClosure κ)
  refine ⟨(l.map f).prod,?_⟩
  funext j
  have hmap : δ ((l.map f).prod) j = (l.map (fun i => δ (f i) j)).prod := by
    let ρ : (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D) →*
        Multiplicative (ZMod 2) := {
      toFun p := δ p j
      map_one' := congrFun δ.map_one j
      map_mul' p q := congrFun (δ.map_mul p q) j }
    change ρ ((l.map f).prod) = _
    rw [map_list_prod,List.map_map]
    rfl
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

/-- Component Dickson coordinates are bijective, with no
component-group model or geometric-label equivalence premise. -/
theorem residualComponentDicksonPointHom_bijective : Function.Bijective (L.residualComponentDicksonPointHom D) := by
  refine ⟨L.residualComponentDicksonPointHom_injective D,?_⟩
  intro ε
  obtain ⟨p,hp⟩ := L.residualDicksonCoordinates_surjective D ε
  exact ⟨p ≫ L.residualComponentProjection D,(L.residualComponentDicksonPointHom_projection D p).trans hp⟩

/-- Same component group on canonical-closure points is the product
indexed by positive even residual factors. This is a POINT equivalence;
the finite-etale scheme isomorphism is not asserted here. -/
def residualComponentDicksonPointsMulEquiv :
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualComponentObject D) ≃*
      ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) :=
  MulEquiv.ofBijective (L.residualComponentDicksonPointHom D) (L.residualComponentDicksonPointHom_bijective D)

/-- Forward source values are retained by the group equivalence. -/
theorem residualComponentDicksonPointsMulEquiv_source
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D) :
    L.residualComponentDicksonPointsMulEquiv D (p ≫ L.residualComponentProjection D) =
      L.residualDicksonCoordinates D (AlgebraicClosure κ) p :=
  L.residualComponentDicksonPointHom_projection D p

end LocalDensityMass.BasedLattice
