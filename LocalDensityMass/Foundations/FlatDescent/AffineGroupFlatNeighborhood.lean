import LocalDensityMass.Foundations.FlatDescent.AffineBasicOpenFlatness
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts
import LocalDensityMass.Lattice.LocalizedStandardBasis

/-! A nonempty flat open for any affine finite-type map to a
reduced affine finite-type group. Domain charts, denominators and the entire
preimage flatness are constructed, not supplied as certificates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Topology MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineGroupFlatNeighborhood
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))}
  [IsAffine G.left] [IsAffine H.left] [LocallyOfFiniteType G.hom]
  [LocallyOfFiniteType H.hom] [IsReduced H.left] [GrpObj H]
  (f : G ⟶ H)

omit [IsAffine G.left] [IsAffine H.left] [LocallyOfFiniteType H.hom] [IsReduced H.left] [GrpObj H] in
/-- Finite type gives finite type of the GIVEN affine map. -/
theorem map_finiteType : LocallyOfFiniteType f.left := by
  have he : f.left ≫ H.hom = G.hom := f.w
  haveI : LocallyOfFiniteType (f.left ≫ H.hom) := by rw [he]; infer_instance
  exact locallyOfFiniteType_of_comp f.left H.hom

omit [IsReduced H.left] [GrpObj H] in
/-- The affine finite-type map is finitely presented over its noetherian target coordinates. -/
theorem map_finitePresentation : LocallyOfFinitePresentation f.left := by
  letI := map_finiteType f
  letI : IsLocallyNoetherian H.left := @LocallyOfFiniteType.isLocallyNoetherian _
    (Spec (CommRingCat.of k)) H.hom inferInstance inferInstance
  letI : IsNoetherianRing Γ(H.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top H.left⟩
  have ht : f.left.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  apply (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mpr
  algebraize [f.left.appTop.hom]
  exact (Algebra.FinitePresentation.of_finiteType (R := Γ(H.left, ⊤))
    (A := Γ(G.left, ⊤))).mp ht

omit [IsReduced H.left] [GrpObj H] in
/-- Chevalley applies to the entire image. It does not assert surjectivity. -/
theorem image_constructible : IsConstructible (Set.range f.left) := by
  letI := map_finitePresentation f
  simpa only [Set.image_univ] using f.left.isConstructible_image
    (IsConstructible.univ : IsConstructible (Set.univ : Set G.left))

/-- Integral chart and localized basis give a nonempty flat target
open with its whole preimage, without point lifts or a flatness premise. -/
theorem nonempty_flat_open : ∃ V : H.left.Opens, (V : Set H.left).Nonempty ∧
    Flat (pullback.fst V.ι f.left) := by
  letI : Nonempty H.left := ⟨(η[H]).left (IsLocalRing.closedPoint k)⟩
  letI : IsNoetherian H.left := { __ := (@LocallyOfFiniteType.isLocallyNoetherian _
    (Spec (CommRingCat.of k)) H.hom inferInstance inferInstance) }
  letI := map_finiteType f
  letI : IsAffineHom f.left := inferInstance
  obtain ⟨V,_,hI,hD,hN⟩ := IntegralAffineTarget.exists_domain H.left
  letI := hD
  letI := hN
  let B : Type u := Γ(H.left,V.1)
  let R : Type u := Γ(G.left,f.left ⁻¹ᵁ V.1)
  have hA : IsAffineOpen (f.left ⁻¹ᵁ V.1) := IsAffineHom.isAffine_preimage _ V.2
  letI : Algebra B R := (f.left.appLE V.1 (f.left ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  letI : Algebra.FiniteType B R := RingHom.finiteType_algebraMap.mp
    (f.left.finiteType_appLE V.2 hA le_rfl)
  obtain ⟨g,o,hdata⟩ := LocalizedStandardBasis.own_basis B R (FractionRing B)
  letI := o
  obtain ⟨_,_,s,p,a,ha,_,_,_,_,_,_,_,_,_,_,Q,_,_,_,_,_,_,_,_,b,_,_,hFlat⟩ := hdata
  have hW : (H.left.basicOpen a : Set H.left).Nonempty := by
    by_contra he
    exact ha ((basicOpen_eq_bot_iff a).mp
      ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp he))
  exact ⟨_,hW,AffineBasicOpenFlatness.flat_basicOpen_pullback f.left V.2 hA a hFlat⟩
end LocalDensityMass.AffineGroupFlatNeighborhood
