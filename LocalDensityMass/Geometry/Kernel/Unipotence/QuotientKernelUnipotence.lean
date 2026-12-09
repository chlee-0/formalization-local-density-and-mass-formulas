import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality
import LocalDensityMass.Foundations.Unipotence.GeometricUnipotenceFromOrders

/-! Quotient-kernel lifts transfer U two-group orders.
The same reduced q-kernel is universally unipotent and has a closed unitriangular group embedding. Whole-kernel field points act unipotently
in every representation, without semisimplicity or a trivial-kernel claim. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance quotientUnipotenceGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance quotientUnipotenceAmbientGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance quotientUnipotenceQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance quotientUnipotenceHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance quotientUnipotenceqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance quotientUnipotencePGroup : GrpObj (L.residualIdentityKernelObject D m hm) := L.residualIdentityKernelGroup D m hm
local instance quotientUnipotenceKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := L.quotientResidualIdentityKernelGroup D m hm
local instance quotientUnipotenceUGroup : GrpObj (L.residualReducedKernelObject D m hm) := L.residualReducedKernelGroup D m hm
local instance quotientUnipotenceNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance quotientUnipotenceComparisonHom : IsMonHom (L.residualIdentityKernelComparison D m hm) := L.residualIdentityKernelComparison_isMonHom D m hm
local instance quotientUnipotenceNHom : IsMonHom (L.quotientReducedKernelToWhole D m hm) := L.quotientReducedKernelToWhole_isMonHom D m hm
local instance quotientUnipotenceNAffine : IsAffine (L.quotientReducedKernelObject D m hm).left := (L.quotientReducedKernel_geometry D m hm).1
local instance quotientUnipotenceNSmooth : Smooth (L.quotientReducedKernelObject D m hm).hom := (L.quotientReducedKernel_geometry D m hm).2.2.1
local instance quotientUnipotenceNReduced : IsReduced (L.quotientReducedKernelObject D m hm).left := (L.quotientReducedKernel_geometry D m hm).2.2.2

/-- Closed-field source-kernel lifts retain both ambient
triangles, including same pi. No arbitrary-test point-surjectivity is asserted. -/
theorem quotientKernelClosurePoint_lift
    (y : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.quotientResidualIdentityKernelObject D m hm) :
    ∃ p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualIdentityKernelObject D m hm,
      p ≫ L.residualIdentityKernelComparison D m hm = y ∧
      (p ≫ L.residualIdentityKernelInclusion D m hm) ≫ L.identityRightInvariantProjection D m hm =
        y ≫ L.quotientResidualIdentityKernelInclusion D m hm := by
  letI := (L.residualIdentityKernel_geometry D m hm).1
  letI := (L.residualIdentityKernel_geometry D m hm).2
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).1
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).2
  letI := (L.residualIdentityKernelComparison_fppf D m hm).2.1
  obtain ⟨p,hp⟩ := AffineGeometricFinite.closure_points_surjective (L.residualIdentityKernelComparison D m hm) y
  dsimp only at hp
  refine ⟨p,hp,?_⟩
  rw [Category.assoc,← L.residualIdentityKernelComparison_triangle,← Category.assoc,hp]

/-- The reduced-test map from the kernel to same U
is injective, by its entire old triangle and both monos. -/
theorem residualKernelReducedPointHom_injective
    (X : Over (NaiveOrthogonal.Base (A := κ))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)] :
    Function.Injective (L.residualKernelReducedPointHom D m hm X) := by
  letI : Mono (L.residualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_mono _
  letI := L.identityKernelInclusion_open D m
  letI : Mono (L.identityKernelInclusion D m) := Over.mono_of_mono_left _
  intro p q h
  apply (cancel_mono (L.residualIdentityKernelInclusion D m hm)).mp
  apply (cancel_mono (L.identityKernelInclusion D m)).mp
  rw [← L.residualKernelReducedPointHom_comp_inclusion,← L.residualKernelReducedPointHom_comp_inclusion,h]

/-- Source-kernel closure-point group inherits U's two-group
orders through the injective whole reduced-test lift, not a containment axiom. -/
theorem residualIdentityKernelClosurePoints_isTwoGroup :
    IsPGroup 2 (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualIdentityKernelObject D m hm) := by
  let X := AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (AlgebraicClosure κ))))
  exact (L.reducedKernelGeometricPoints_isTwoGroup D m hm (AlgebraicClosure κ)).of_injective
    (L.residualKernelReducedPointHom D m hm X) (L.residualKernelReducedPointHom_injective D m hm X)

/-- Same whole q-kernel has two-group closure points from
true closed-field comparison lifts. No statement about its nonreduced tests. -/
theorem quotientKernelClosurePoints_isTwoGroup :
    IsPGroup 2 (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.quotientResidualIdentityKernelObject D m hm) := by
  exact (L.residualIdentityKernelClosurePoints_isTwoGroup D m hm).of_surjective
    (GroupSchemeKernel.pointHom (L.residualIdentityKernelComparison D m hm) _)
    (fun y => by obtain ⟨p,hp,_⟩ := L.quotientKernelClosurePoint_lift D m hm y; exact ⟨p,hp⟩)

/-- Its reduction inherits whole closure-point two-group orders. -/
theorem quotientReducedKernelClosurePoints_isTwoGroup :
    IsPGroup 2 (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.quotientReducedKernelObject D m hm) := by
  letI := L.quotientReducedKernelToWhole_closed D m hm
  letI : Mono (L.quotientReducedKernelToWhole D m hm) := Over.mono_of_mono_left _
  exact (L.quotientKernelClosurePoints_isTwoGroup D m hm).of_injective
    (GroupSchemeKernel.pointHom (L.quotientReducedKernelToWhole D m hm) _)
    (fun _ _ h => (cancel_mono _).mp h)

/-- Finite reduced FT geometry and geometric orders construct
universal rational scheme unipotence over residue field. Connectedness of
this finite reduced group is neither assumed nor inferred. -/
theorem quotientReducedKernel_unipotent : SchemeLinear.IsUnipotent (L.quotientReducedKernelObject D m hm) :=
  SchemeLinear.unipotent_of_geometric_two_group (K := AlgebraicClosure κ) _
    (L.quotientReducedKernelClosurePoints_isTwoGroup D m hm)

/-- Residue field closed unitriangular group embedding is constructed
from universal unipotence. No embedding or scalar-unipotence certificate. -/
theorem quotientReducedKernel_unitriangular : Unitriangular.HasClosedGroupEmbedding (L.quotientReducedKernelObject D m hm) :=
  SchemeLinear.closed_unitriangular_embedding_of_unipotent κ _ (L.quotientReducedKernel_unipotent D m hm)

/-- Every scheme test has a two-group of reduced-kernel
points, including nonreduced/nonaffine tests with no receiving hypotheses. -/
theorem quotientReducedKernelPoints_isTwoGroup (X : Over (NaiveOrthogonal.Base (A := κ))) :
    IsPGroup 2 (X ⟶ L.quotientReducedKernelObject D m hm) :=
  SchemeLinear.points_isTwoGroup_of_unitriangular _ (L.quotientReducedKernel_unitriangular D m hm) X

variable (K : Type u) [Field K] [Algebra κ K]
local instance quotientUnipotenceFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj
local instance quotientUnipotenceFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance quotientUnipotenceFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance quotientUnipotenceFieldqHom : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm)) := inferInstance
local instance quotientUnipotenceInclusionHom : IsMonHom (L.quotientReducedKernelInclusion D m hm) := L.quotientReducedKernelInclusion_isMonHom D m hm
local instance quotientUnipotenceFieldInclusionHom : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.quotientReducedKernelInclusion D m hm)) := inferInstance

/-- Proper arbitrary-test scalar group equivalence transports the embedding's two-group law to scalar reduction over every receiving field. -/
theorem quotientReducedKernelFieldPoints_isTwoGroup
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    IsPGroup 2 (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)) := by
  exact (L.quotientReducedKernelPoints_isTwoGroup D m hm
    (Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).of_injective
      (ScalarFiber.testPointsMulEquiv _ _ X).toMonoidHom (ScalarFiber.testPointsMulEquiv _ _ X).injective

/-- Whole q_K field-point kernel is a TWO-group over every
receiving field. Scalar reduced lifts of field points and
the embedding construct the exponent. No arbitrary-test surjectivity. -/
theorem quotientFieldKernelPoints_isTwoGroup :
    IsPGroup 2 (GroupSchemeKernel.pointHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm)) (AffineEtaleReduction.affine (A := K) K)).ker := by
  let X := AffineEtaleReduction.affine (A := K) K
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
  intro y
  obtain ⟨a,ha,_⟩ := L.quotientReducedKernelField_kernel_unique_lift D m hm K X y.val y.property
  obtain ⟨r,hr⟩ := L.quotientReducedKernelFieldPoints_isTwoGroup D m hm K X a
  refine ⟨r,Subtype.ext ?_⟩
  have h := congrArg (GroupSchemeKernel.pointHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.quotientReducedKernelInclusion D m hm)) X) hr
  rw [map_pow,map_one] at h
  change (a ≫ _)^(2^r) = 1 at h
  rw [ha] at h
  exact h

/-- Every representation of Q_K points is unipotent on the
whole q_K field-point kernel, with exact 2-power order/exponent.
Noncommutative and zero receiving endomorphism algebras are included. -/
theorem quotientFieldKernelPoint_representation_unipotent
    (B : Type u) [Ring B] [Algebra K B]
    (ρ : (AffineEtaleReduction.affine (A := K) K ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) →* B)
    (y : AffineEtaleReduction.affine (A := K) K ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
    (hy : y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1) :
    ∃ r : ℕ, orderOf y = 2^r ∧ (ρ y-1)^(2^r) = 0 ∧ IsNilpotent (ρ y-1) := by
  let f := GroupSchemeKernel.pointHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm)) (AffineEtaleReduction.affine (A := K) K)
  let z : f.ker := ⟨y,hy⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r,hr⟩ := IsPGroup.iff_orderOf.mp (L.quotientFieldKernelPoints_isTwoGroup D m hm K) z
  have he : orderOf y = 2^r := (Subgroup.orderOf_mk _ _).symm.trans hr
  have hp : y^(2^r) = 1 := by rw [← he,pow_orderOf_eq_one]
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  have hn := CharacteristicTwoUnipotence.representation_pow (k := K) ρ y r hp
  exact ⟨r,he,hn,⟨2^r,hn⟩⟩

variable [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
local instance quotientUnipotenceFieldNAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)).left := (GeometricComponentModel.field_geometry (K := K) _).1
local instance quotientUnipotenceFieldNSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)).hom := (L.quotientReducedKernelField_geometry D m hm K).2.1
local instance quotientUnipotenceFieldNReduced : IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)).left := (L.quotientReducedKernelField_geometry D m hm K).2.2

/-- Same receiving-field reduced subgroup is universally rational-
unipotent from geometry and all-scheme two-group orders. -/
theorem quotientReducedKernelField_unipotent : SchemeLinear.IsUnipotent
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)) :=
  SchemeLinear.unipotent_of_closed_field_two_group (k := κ) _ (L.quotientReducedKernelFieldPoints_isTwoGroup D m hm K _)

/-- Closed receiving-field unitriangular group embedding of the
 scalar reduction, rather than an assumed unipotence base-change theorem. -/
theorem quotientReducedKernelField_unitriangular : Unitriangular.HasClosedGroupEmbedding
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)) :=
  SchemeLinear.closed_unitriangular_embedding_of_unipotent K _ (L.quotientReducedKernelField_unipotent D m hm K)
end LocalDensityMass.BasedLattice
