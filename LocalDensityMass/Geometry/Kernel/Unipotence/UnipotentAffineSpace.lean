import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentGaQuotientGeometry
import LocalDensityMass.Foundations.FiniteGroups.FiniteAffineSpaceCoordinates
import LocalDensityMass.Geometry.Smoothening.SmoothConnectedZeroGroup
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedGaAffine
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryGa

/-! Milne14.63/14.66 as finite-natural induction on the same group.
Every positive step constructs its central Ga and invariant quotient.
The resulting affine-space comparison is a scheme iso, not a group split. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.UnipotentAffineSpace
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
local instance inductionGaGroup : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance inductionGaAffine : IsAffine (AdditiveGroupScheme.object κ).left := inferInstanceAs (IsAffine (Spec _))

/-- Group geometry supplies a finite natural dimension without a certificate. -/
theorem finite_dimension (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G]
    [IsAffine G.left] [Smooth G.hom] :
    ∃ n : ℕ, topologicalKrullDim G.left = (n : WithBot ENat) := by
  obtain ⟨g,h,t,hg,hh,ht,hgt⟩ := GroupSchemeKernel.nat_dimensions (𝟙 G) (by infer_instance)
  exact ⟨g,hg⟩

/-- The quotient in the induction is an arbitrary next group, not a lattice model.
Its geometry, rational unipotence and geometric connectedness are derived. -/
theorem exists_productIso_of_dimension (n : ℕ) :
    ∀ (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left]
      [Smooth G.hom] [ConnectedSpace G.left]
      [ConnectedSpace (AffineCenter.geometricCoordinateObject G (AlgebraicClosure κ)).left],
      SchemeLinear.IsUnipotent G → topologicalKrullDim G.left = (n : WithBot ENat) →
      Nonempty (G ≅ FiniteAdditiveProductCoordinates.object κ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ _ hconn hG hd
    letI : LocallyOfFiniteType G.hom := inferInstance
    by_cases hn : n = 0
    · subst n
      have hd0 : topologicalKrullDim G.left = 0 := by simpa only [Nat.cast_zero] using hd
      exact ⟨(SmoothConnectedZeroGroup.unitIso G hd0).trans
        (FiniteAffineSpaceCoordinates.zeroUnitIso κ).symm⟩
    have hp : 0 < topologicalKrullDim G.left := by
      rw [hd]
      exact_mod_cast Nat.pos_of_ne_zero hn
    obtain ⟨j,hj,hclosed,hcentral⟩ := AffineCenter.central_exists_central_Ga G hG hp
    letI : IsMonHom j := hj
    letI : IsClosedImmersion j.left := hclosed
    let hN := ClosedGa.normal_of_universallyCentral j hcentral
    let Q := ClosedGa.quotientObject j hN
    letI : GrpObj Q := ClosedGa.quotientGroup j hN
    letI : IsAffine Q.left := inferInstanceAs (IsAffine (Spec _))
    letI : Smooth Q.hom := FiniteFieldInvariantQuotient.smooth j hN
    letI : ConnectedSpace Q.left := FiniteFieldInvariantQuotient.connected j hN
    letI : ConnectedSpace (AffineCenter.geometricCoordinateObject Q (AlgebraicClosure κ)).left :=
      ClosedGa.quotient_geometric_connected j hN
    have hQ : SchemeLinear.IsUnipotent Q := FiniteFieldInvariantQuotient.unipotent j hN hG
    obtain ⟨g,h,hg,hh,hgt,hlt⟩ := ClosedGa.cokernel_nat_dimension_drop (jGa := j) (hN := hN)
    have hgn : g = n := by exact_mod_cast hg.symm.trans hd
    have hhn : h < n := by omega
    obtain ⟨eQ⟩ := ih h hhn Q hQ hh
    have he : h + 1 = n := by omega
    have e : G ≅ FiniteAdditiveProductCoordinates.object κ (h+1) :=
      (ClosedGa.cokernelProductIso (jGa := j) (hN := hN)).trans
        ((tensorIso eQ (Iso.refl (AdditiveGroupScheme.object κ))).trans
          (FiniteAffineSpaceCoordinates.successorIso κ h))
    exact ⟨by simpa only [he] using e⟩

/-- Affine space over the base field, with its exact dimension. -/
theorem exists_nativeIso_of_dimension
    (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left]
    [Smooth G.hom] [ConnectedSpace G.left]
    [ConnectedSpace (AffineCenter.geometricCoordinateObject G (AlgebraicClosure κ)).left]
    (hG : SchemeLinear.IsUnipotent G) (n : ℕ)
    (hd : topologicalKrullDim G.left = (n : WithBot ENat)) :
    Nonempty (G ≅ FiniteAffineSpaceCoordinates.coordinateAlgebra κ n) := by
  obtain ⟨e⟩ := exists_productIso_of_dimension n G hG hd
  exact ⟨e.trans (FiniteAffineSpaceCoordinates.nativeIso κ n)⟩

/-- No finite-dimension or affine-model certificate: the group chooses its n. -/
theorem exists_nativeIso
    (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left]
    [Smooth G.hom] [ConnectedSpace G.left]
    [ConnectedSpace (AffineCenter.geometricCoordinateObject G (AlgebraicClosure κ)).left]
    (hG : SchemeLinear.IsUnipotent G) :
    ∃ n : ℕ, topologicalKrullDim G.left = (n : WithBot ENat) ∧
      Nonempty (G ≅ FiniteAffineSpaceCoordinates.coordinateAlgebra κ n) := by
  obtain ⟨n,hd⟩ := finite_dimension G
  exact ⟨n,hd,exists_nativeIso_of_dimension G hG n hd⟩
end LocalDensityMass.UnipotentAffineSpace
