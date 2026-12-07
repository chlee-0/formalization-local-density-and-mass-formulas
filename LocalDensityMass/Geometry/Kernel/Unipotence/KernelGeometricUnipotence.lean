import LocalDensityMass.Geometry.Kernel.Unipotence.KernelOddPrimeExclusion
import LocalDensityMass.Foundations.Representations.CharacteristicTwoUnipotence
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic
import LocalDensityMass.Foundations.Unipotence.SchemeLinearUnipotence
import LocalDensityMass.Manuscript.Section05.ResidualProductMap
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin

/-!
# Geometric-point unipotence of the reduced kernel

The characteristic-two operator identity turns 2-power order into pointwise
unipotence. Apply smoothness of the residual product map and Milne's Corollary 14.12.
The common fixed vector follows from Kolchin's theorem in TauCeti's
`LinearAlgebra.Eigenspace.JointEigenvector.Kolchin`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory

namespace LocalDensityMass.Manuscript.Section05

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- The geometric-point criterion of Milne 14.12 in the representation
formulation. Kolchin gives the common geometric fixed vector and smoothness
allows the fixed-vector equations to descend to the coaction. -/
theorem isUnipotent_of_geometricPoint_nilpotent
    {κ : Type u} [Field κ] [Fintype κ]
    (E : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj E] [IsAffine E.left]
    [LocallyOfFiniteType E.hom] (hsmooth : Smooth E.hom)
    (hpoint : ∀ (V : Type u) [AddCommGroup V] [Module κ V] [Module.Finite κ V] [Nontrivial V],
      ∀ (N : ℕ) (b : Basis (Fin N) κ V) (r : SchemeLinear.Representation E b)
        (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ E),
        IsNilpotent (SchemeLinear.operators E b r (AlgebraicClosure κ) p - 1)) :
    SchemeLinear.IsUnipotent E := by
  let K := AlgebraicClosure κ
  let R := SchemeLinear.coordinateRing E
  letI : Smooth E.hom := hsmooth
  letI : Algebra.FiniteType κ R := ComponentAffine.globalFiniteType E
  letI : Algebra.Smooth κ R := AffineReducedField.global_smooth E
  letI : _root_.IsReduced R := SmoothFieldReduced.reduced (K := κ)
  letI : _root_.IsReduced (K ⊗[κ] R) := FiniteFieldReducedTensor.reduced κ K R
  intro V _ _ _ _ N b r
  letI : Module.Finite K (K ⊗[κ] V) := Module.Finite.of_basis (b.baseChange K)
  letI : Nontrivial (K ⊗[κ] V) := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [Module.finrank_baseChange]
    exact Module.finrank_pos)
  obtain ⟨z, hz, hfixed⟩ :=
    _root_.Representation.exists_common_fixed_vector_of_isUnipotent
      (SchemeLinear.operators E b r K) (hpoint V N b r)
  apply CoactionInvariants.invariant_of_geometric_fixed K (SchemeLinear.coaction E b r)
  refine ⟨z, hz, ?_⟩
  intro p
  have h := hfixed (AffineEtaleReduction.affineMap p ≫ SchemeLinear.universalPoint E)
  rw [SchemeLinear.operators_coaction] at h
  simpa only [SchemeLinear.universalPoint, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    AffineEtaleReduction.coordinates_affineMap] using h

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local instance kernelUnipotenceReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance kernelUnipotenceReducedAffine :
    IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance kernelUnipotenceReducedFinite :
    LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- A geometric point of the U acts unipotently in every representation by the characteristic-two power identity at its 2-power order. -/
theorem residualReducedKernelPoint_operator_sub_one_nilpotent
    {V : Type u} [AddCommGroup V] [Module κ V] {N : ℕ}
    (b : Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (L.residualReducedKernelObject D m hm) b)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.residualReducedKernelObject D m hm) :
    IsNilpotent
      (SchemeLinear.operators (L.residualReducedKernelObject D m hm) b r
        (AlgebraicClosure κ) p - 1) := by
  let ρ := SchemeLinear.operators (L.residualReducedKernelObject D m hm) b r
    (AlgebraicClosure κ)
  obtain ⟨s, hs⟩ := residualReducedKernelPoint_order_two_pow L D m hm (AlgebraicClosure κ) p
  have hp : p ^ (2^s) = 1 := by rw [← hs, pow_orderOf_eq_one]
  exact CharacteristicTwoUnipotence.sub_one_nilpotent (k := AlgebraicClosure κ) (ρ p) s
    (by rw [← map_pow, hp, map_one])

/-- Unipotence of U, using smoothness of the residual product map and
the geometric-point criterion with the characteristic-two operator calculation. -/
theorem residualReducedKernel_smooth_unipotent :
    Smooth (L.residualReducedKernelObject D m hm).hom ∧
      SchemeLinear.IsUnipotent (L.residualReducedKernelObject D m hm) := by
  have hsmooth : Smooth (L.residualReducedKernelObject D m hm).hom := by
    letI : GrpObj (L.componentResidueObject D m) :=
      L.componentResidueGroupObject D m
    letI : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
    let f := L.residualProductMap D m hm
    letI : IsMonHom f := L.residualProductMap_isMonHom D m hm
    letI : Smooth (GroupSchemeKernel.baseProjection f).left :=
      MorphismProperty.of_isPullback (P := @Smooth) (GroupSchemeKernel.scheme_isPullback f)
        (L.residual_product_map_smooth_surjective D m hm).1
    letI : Smooth (𝟙_ (Over (NaiveOrthogonal.Base (A := κ)))).hom := by
      change Smooth (𝟙 (NaiveOrthogonal.Base (A := κ)))
      infer_instance
    haveI : Smooth (L.residualKernelObject D m hm).hom := by
      change Smooth (GroupSchemeKernel.object f).hom
      rw [← (GroupSchemeKernel.baseProjection f).w]
      infer_instance
    let e := L.residualKernelReductionIsoOfSmoothness D m hm (AlgebraicClosure κ)
      (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
    letI : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    rw [← e.inv.w]
    infer_instance
  refine ⟨hsmooth, isUnipotent_of_geometricPoint_nilpotent
    (L.residualReducedKernelObject D m hm) hsmooth ?_⟩
  intro V _ _ _ _ N b r p
  exact residualReducedKernelPoint_operator_sub_one_nilpotent L D m hm b r p

end LocalDensityMass.Manuscript.Section05
