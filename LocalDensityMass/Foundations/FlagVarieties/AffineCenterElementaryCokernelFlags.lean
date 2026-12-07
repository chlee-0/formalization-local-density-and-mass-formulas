import LocalDensityMass.Geometry.Kernel.Unipotence.AffineUnipotentGroupLike
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelUnipotence
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelGroupLike
import LocalDensityMass.Foundations.HopfAlgebras.GroupLikeSpanningTrivial

noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)

include hG in
/-- Same constructed Q chooses an lowering basis for every finite
coordinate family,using its already derived rational scheme unipotence. -/
theorem centralEnvelopingCokernel_flags :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    ∀ s : Finset (centralEnvelopingCokernelAlgebra G),
      ∃ N : ℕ, ∃ c : Basis (Fin N) κ (AffineFiniteCoalgebraCore.carrier (k := κ)
        (centralEnvelopingCokernelAlgebra G) s), ∀ j : Fin N,
        TensorProduct.map (Submodule.span κ {x | ∃ i : Fin N, i.val < j.val ∧ c i = x}).mkQ
          LinearMap.id (CoactionInvariants.defect
            (AffineFiniteCoalgebraCore.coaction (k := κ)
              (centralEnvelopingCokernelAlgebra G) s) (c j)) = 0 := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  intro s
  exact FiniteCoordinateRepresentation.adapted_basis
    (centralEnvelopingCokernelAlgebra G) s
    (centralEnvelopingCokernel_unipotent G hG)

include hG in
/-- Same constructed Q has only the unit group-like after every field extension. -/
theorem centralEnvelopingCokernel_scalar_groupLike_eq_one :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (K : Type u) [Field K] [Algebra κ K]
      (a : K ⊗[κ] centralEnvelopingCokernelAlgebra G),
      IsGroupLikeElem K a → a = 1 := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  exact AffineUnipotentGroupLike.groupLike_eq_one
    (centralEnvelopingCokernelAlgebra G)
    (centralEnvelopingCokernel_unipotent G hG)

include hG in
/-- Group-like spanning and rational unipotence generate all coordinates by scalars. -/
theorem centralEnvelopingCokernel_scalar_surjective :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    Function.Surjective (algebraMap κ (centralEnvelopingCokernelAlgebra G)) := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  let K : Type u := AlgebraicClosure κ
  apply GroupLikeSpanningTrivial.scalar_surjective_descends K
  exact GroupLikeSpanningTrivial.scalar_surjective (K := K)
    (R := K ⊗[κ] centralEnvelopingCokernelAlgebra G)
    (centralEnvelopingCokernel_groupLike_span G hG K)
    (centralEnvelopingCokernel_scalar_groupLike_eq_one G hG K)

/-- Same constructed Q coordinate algebra equivalence with κ. -/
def centralEnvelopingCokernelScalarEquiv :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    (centralEnvelopingCokernelAlgebra G) ≃ₐ[κ] κ := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  exact GroupLikeSpanningTrivial.equivScalar
    (centralEnvelopingCokernel_scalar_surjective G hG)

include hG in
/-- Every scheme test has only the unit point of same constructed Q. -/
theorem centralEnvelopingCokernel_all_points_one :
    letI target := centralEnvelopingCokernelGroup G hG
    ∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
      (p : X ⟶ centralEnvelopingCokernelObject G), p = 1 := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  exact AffineScalarTriviality.all_points_one
    (centralEnvelopingCokernelAlgebra G)
    (centralEnvelopingCokernel_scalar_surjective G hG)

end LocalDensityMass.AffineCenter
