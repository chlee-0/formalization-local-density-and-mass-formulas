import LocalDensityMass.Foundations.GroupSchemes.SeparablePowerRoots
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.QuotientPowerDominance

/-! Same H0's residual operators form an jointly faithful family.
Separable minimal polynomials give same-group square roots. A nonempty separability open implies square dominance; existence is OPEN. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance separableHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance separableHAffine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance separableHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
local instance separableProductGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance separableFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
local instance separableInclusionHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D
local instance separableInclusionClosed : IsClosedImmersion (L.residualIdentityInclusion D).left := L.residualIdentityInclusion_closed D
local instance separableInclusionMono : Mono (L.residualIdentityInclusion D) := Over.mono_of_mono_left _

/-- The same reduced factor acts on its residual
space, not on a substituted symplectic quotient or regular coordinate carrier. -/
def residualReducedFieldOperator (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI := L.residualModule D i
    (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →*
      Module.End K (K ⊗[κ] L.Residual D i) := by
  letI := L.residualModule D i
  exact (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i))).subtype).comp
    (L.residualReducedOrthogonalMulEquiv D i K).toMonoidHom

theorem residualReducedFieldOperator_injective (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    Function.Injective (L.residualReducedFieldOperator D i K) := by
  intro x y h
  apply (L.residualReducedOrthogonalMulEquiv D i K).injective
  apply Subtype.ext
  ext v
  exact LinearMap.congr_fun h v

/-- Same H0 point followed by its inclusion and factor
projection retains the whole quadratic action. -/
def residualIdentityFieldOperator (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI := L.residualModule D i
    (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D) →*
      Module.End K (K ⊗[κ] L.Residual D i) := by
  letI := L.residualModule D i
  letI := L.residualProductProjection_isMonHom D i
  exact (L.residualReducedFieldOperator D i K).comp
    (GroupSchemeKernel.pointHom (L.residualIdentityInclusion D ≫ L.residualProductProjection D i) _)

/-- All residual factors jointly detect H0 points. Individual
factor actions need not be faithful; zero factors and empty support are retained. -/
theorem residualIdentityFieldOperator_jointly_injective (K : Type u) [Field K] [Algebra κ K]
    (x y : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D)
    (h : ∀ i, L.residualIdentityFieldOperator D i K x = L.residualIdentityFieldOperator D i K y) : x = y := by
  apply (cancel_mono (L.residualIdentityInclusion D)).mp
  apply (L.residualProductPointsMulEquiv D _).injective
  funext i
  exact L.residualReducedFieldOperator_injective D i K (h i)

/-- Only the finite support is needed for joint detection; omitted
factors are internally the retained terminal groups, including empty support. -/
theorem residualIdentityFieldOperator_active_jointly_injective (K : Type u) [Field K] [Algebra κ K]
    (x y : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D)
    (h : ∀ i : ↑(L.residualIndices D),
      L.residualIdentityFieldOperator D i.val K x = L.residualIdentityFieldOperator D i.val K y) : x = y := by
  apply L.residualIdentityFieldOperator_jointly_injective D K x y
  intro i
  by_cases hi : i ∈ L.residualIndices D
  · exact h ⟨i,hi⟩
  · letI := L.residualReducedQuadraticTest_subsingleton D i hi (AffineEtaleReduction.affine (A := κ) K)
    exact congrArg (L.residualReducedFieldOperator D i K) (Subsingleton.elim _ _)

/-- True geometric and test groups are properly identified,
retaining all scalar projections, units and products. -/
def residualIdentityGeometricPointEquiv :
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.residualIdentityObject D)) ≃*
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualIdentityObject D) :=
  (ScalarFiber.preIsoPoints _ (ComponentAffine.sameFieldTestIso (k := AlgebraicClosure κ)).symm).trans
    (ScalarFiber.pointsMulEquiv _ _)

local instance separableFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) := Functor.grpObjObj

/-- Same canonical H0 owns irreducibility via its connected scalar
identity fibre and Smooth geometry. No ambient certificate is received. -/
theorem residualIdentity_geometric_irreducible : IrreducibleSpace
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).left := by
  let K := AlgebraicClosure κ
  let H := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)
  letI : LocallyOfFiniteType H.hom := (GeometricComponentModel.field_geometry (K := K) _).2
  letI : Smooth (L.residualIdentityObject D).hom := L.residualIdentity_smooth D
  letI : Smooth H.hom := by
    change Smooth (CategoryTheory.Limits.pullback.snd (L.residualIdentityObject D).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))
    infer_instance
  letI : IsReduced H.left := AffineReducedField.smooth_reduced _
  letI : IsNoetherian H.left := { __ := (@LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of K)) H.hom inferInstance inferInstance) }
  let e := LeftTensorGroup.iso (k := κ) (L.residualIdentityRing D) K
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := K) (K ⊗[κ] L.residualIdentityRing D)).left :=
    L.residualIdentity_geometricallyConnected D
  letI : ConnectedSpace H.left := e.inv.left.homeomorph.surjective.connectedSpace e.inv.left.continuous
  exact ConnectedGroupIrreducible.irreducible H

/-- Separability on every residual action gives odd order for
same true geometric H0 point, using finite coefficient fields. -/
theorem residualIdentityGeometricPoint_odd_of_separable
    (x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D))
    (hs : ∀ i : ↑(L.residualIndices D), (minpoly (AlgebraicClosure κ)
      (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ) (L.residualIdentityGeometricPointEquiv D x))).Separable) :
    Odd (orderOf x) := by
  let K := AlgebraicClosure κ
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  let G := AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D
  let e := L.residualIdentityGeometricPointEquiv D
  let y : G := e x
  let R (i : ↑(L.residualIndices D)) : Type u :=
    letI := L.residualModule D i.val
    Module.End K (K ⊗[κ] L.Residual D i.val)
  letI : ∀ i, Ring (R i) := fun i => by
    dsimp only [R]
    infer_instance
  letI : ∀ i, Algebra K (R i) := fun i => by
    dsimp only [R]
    infer_instance
  let ρ : ∀ i : ↑(L.residualIndices D), G →* R i :=
    fun i => L.residualIdentityFieldOperator D i.val K
  have hρ : ∀ a b : G, (∀ i, ρ i a = ρ i b) → a = b :=
    L.residualIdentityFieldOperator_active_jointly_injective D K
  have hfin : IsOfFinOrder y :=
    AffineFiniteFieldPoints.isOfFinOrder (L.residualIdentityObject D) y
  have hy : Odd (orderOf y) :=
    SeparableOddOrder.odd_of_separable_family (K := K) (G := G) (R := R) ρ hρ y hfin hs
  have he : orderOf y = orderOf x := e.orderOf_eq x
  exact he ▸ hy

/-- Concrete classical frontier: a nonempty open of separable residual operators proves dominance of same H0's square morphism.
Open existence remains explicit, not supplied by reductivity. -/
theorem residualIdentityGeometric_square_dominant_of_separable_open
    (O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).left)
    (hO : IsOpen O) (hne : O.Nonempty)
    (hs : ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D),
      x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O → ∀ i : ↑(L.residualIndices D),
      (minpoly (AlgebraicClosure κ) (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ)
        (L.residualIdentityGeometricPointEquiv D x))).Separable) :
    IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^2).left := by
  letI := L.residualIdentity_geometric_irreducible D
  letI : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).hom :=
    (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).2
  exact OddOrderSquareRoot.square_dominant_of_odd_open _ O hO hne
    (fun x hx => L.residualIdentityGeometricPoint_odd_of_separable D x (hs x hx))

/-- Roots live in the same true canonical H0 point group; they are
powers, retaining every old scalar, projection and quadratic action. -/
theorem residualIdentityGeometricPoint_square_root_of_separable
    (x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D))
    (hs : ∀ i : ↑(L.residualIndices D), (minpoly (AlgebraicClosure κ)
      (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ) (L.residualIdentityGeometricPointEquiv D x))).Separable) :
    ∃ y, y^2 = x ∧ Odd (orderOf y) ∧ Commute y x :=
  OddOrderSquareRoot.exists_odd_root x (L.residualIdentityGeometricPoint_odd_of_separable D x hs)

/-- A characteristic-polynomial open for the residual
spaces suffices. No generic regular-representation characteristic polynomial,
source eigenbasis or torus is supplied. Existence of this open remains OPEN. -/
theorem residualIdentityGeometric_square_dominant_of_charpoly_open
    (O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).left)
    (hO : IsOpen O) (hne : O.Nonempty)
    (hs : ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D),
      x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O → ∀ i : ↑(L.residualIndices D),
      letI := L.residualModule D i.val
      letI : Module.Finite (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] L.Residual D i.val) :=
        Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange (AlgebraicClosure κ))
      (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ)
        (L.residualIdentityGeometricPointEquiv D x)).charpoly.Separable) :
    IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^2).left := by
  apply L.residualIdentityGeometric_square_dominant_of_separable_open D O hO hne
  intro x hx i
  letI := L.residualModule D i.val
  letI : Module.Finite (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] L.Residual D i.val) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange (AlgebraicClosure κ))
  exact (hs x hx i).of_dvd (minpoly.dvd _ _ (LinearMap.aeval_self_charpoly _))

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance separableQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance separableNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance separableFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance separableFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj

/-- Same true reduced q-kernel endpoint from a classical-factor
separability open. This open is explicit and unconstructed. No unconditional
kernel triviality, whole-kernel reducedness or J equality is asserted. -/
theorem quotientGeometricReducedKernel_eq_one_of_residual_separable_open
    (O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).left)
    (hO : IsOpen O) (hne : O.Nonempty)
    (hs : ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D),
      x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O → ∀ i : ↑(L.residualIndices D),
      (minpoly (AlgebraicClosure κ) (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ)
        (L.residualIdentityGeometricPointEquiv D x))).Separable) :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)), p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1) ∧
    Nonempty ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))) := by
  exact L.quotientGeometricReducedKernel_eq_one_of_target_square D m hm
    (L.residualIdentityGeometric_square_dominant_of_separable_open D O hO hne hs)
end LocalDensityMass.BasedLattice
