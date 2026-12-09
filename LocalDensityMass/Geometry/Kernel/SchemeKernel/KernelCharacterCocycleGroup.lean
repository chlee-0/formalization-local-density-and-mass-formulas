import LocalDensityMass.Foundations.Unipotence.SchemeCocycleGroup
import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCharacterMultiplicationDefect

/-! The same regular graph quotient is a group map for the descended law.
All formulas retain arbitrary scheme tests and the positive defect sign. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.KernelCharacterCocycleGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance quotientGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [IsCommMonObj H]
  (f : E ⟶ H) [IsMonHom f] (t : E ⟶ AdditiveGroupScheme.object k)
  (c : H ⊗ H ⟶ AdditiveGroupScheme.object k) (hc : SchemeAdditiveCocycle.Normalized c)
  (hd : (f ⊗ₘ f) ≫ c = KernelCharacterMultiplicationDefect.map t)
  (ht : η[E] ≫ t = η[AdditiveGroupScheme.object k])

/-- The product UNIT is the same scheme anchor for the group. -/
theorem unit_anchor :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
    η[H ⊗ AdditiveGroupScheme.object k] = lift η[H] η[AdditiveGroupScheme.object k] := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  have h := SchemeCocycleGroup.one_coordinates c hc (𝟙_ (Over (NaiveOrthogonal.Base (A := k))))
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Hom.one_def,toUnit_unit,Category.id_comp,lift_fst] using h.1
  · simpa only [Hom.one_def,toUnit_unit,Category.id_comp,lift_snd] using h.2

include ht in
theorem map_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
    (1 : X ⟶ E ⊗ AdditiveGroupScheme.object k) ≫ GaGraphQuotientScheme.map f t = 1 := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,GaGraphQuotientScheme.map_fst,← Category.assoc,MonObj.one_comp,MonObj.one_comp]
    exact (SchemeCocycleGroup.one_coordinates c hc X).1.symm
  · rw [Category.assoc,GaGraphQuotientScheme.map_snd,MonObj.comp_mul,← Category.assoc,
      MonObj.one_comp,GaGraphQuotientScheme.coordinate_one t ht,MonObj.one_comp,one_mul]
    exact (SchemeCocycleGroup.one_coordinates c hc X).2.symm

variable [IsCommMonObj E]

include hd in
theorem map_mul (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ E ⊗ AdditiveGroupScheme.object k) :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
    (p*q) ≫ GaGraphQuotientScheme.map f t =
      (p ≫ GaGraphQuotientScheme.map f t)*(q ≫ GaGraphQuotientScheme.map f t) := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  have h := SchemeCocycleGroup.mul_coordinates c hc X
    (p ≫ GaGraphQuotientScheme.map f t) (q ≫ GaGraphQuotientScheme.map f t)
  have hfirst (r : X ⟶ E ⊗ AdditiveGroupScheme.object k) :
      (r ≫ GaGraphQuotientScheme.map f t) ≫ fst _ _ = (r ≫ fst _ _) ≫ f := by
    rw [Category.assoc,GaGraphQuotientScheme.map_fst,← Category.assoc]
  have hsecond (r : X ⟶ E ⊗ AdditiveGroupScheme.object k) :
      (r ≫ GaGraphQuotientScheme.map f t) ≫ snd _ _ = ((r ≫ fst _ _) ≫ t)*(r ≫ snd _ _) := by
    rw [Category.assoc,GaGraphQuotientScheme.map_snd,MonObj.comp_mul,← Category.assoc]
  apply CartesianMonoidalCategory.hom_ext
  · rw [h.1]
    simp only [Category.assoc,GaGraphQuotientScheme.map_fst,MonObj.mul_comp]
  · rw [h.2,hsecond,hsecond,hsecond,hfirst,hfirst]
    have hv := congrArg (fun z => lift (p ≫ fst E (AdditiveGroupScheme.object k))
      (q ≫ fst E (AdditiveGroupScheme.object k)) ≫ z) hd
    rw [← Category.assoc,lift_map,KernelCharacterMultiplicationDefect.map_points] at hv
    change SchemeAdditiveCocycle.value c ((p ≫ fst _ _) ≫ f) ((q ≫ fst _ _) ≫ f) =
      KernelCharacterMultiplicationDefect.point t (p ≫ fst _ _) (q ≫ fst _ _) at hv
    rw [hv]
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    simp only [AdditiveGroupScheme.schemePoints_mul,KernelCharacterMultiplicationDefect.point_value,
      MonObj.mul_comp]
    abel

include ht hd in
/-- Both group diagrams, with target group explicitly bound. -/
theorem map_isMonHom :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
    IsMonHom (GaGraphQuotientScheme.map f t) := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  exact ProductGroup.isMonHom_of_points _ (map_one f t c hc ht) (map_mul f t c hc hd)
variable {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) f η[H])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ] (hn : n ≫ t = φ)

include hk hn in
/-- Same negative graph is the whole kernel for the bottom group UNIT. -/
theorem graph_isPullback :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
    IsPullback (GaGraphPushout.graph n φ) (toUnit N) (GaGraphQuotientScheme.map f t)
      η[H ⊗ AdditiveGroupScheme.object k] := by
  have hp := GaGraphQuotientScheme.graph_isPullback f t n hk φ hn
  have hu : η[H ⊗ AdditiveGroupScheme.object k] = lift η[H] η[AdditiveGroupScheme.object k] := by
    apply CartesianMonoidalCategory.hom_ext
    · have h : (1 : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ H ⊗ AdditiveGroupScheme.object k) ≫ fst H (AdditiveGroupScheme.object k) = 1 := MonObj.one_comp _
      simpa only [Hom.one_def,toUnit_unit,Category.id_comp,lift_fst] using h
    · have h : (1 : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ H ⊗ AdditiveGroupScheme.object k) ≫ snd H (AdditiveGroupScheme.object k) = 1 := MonObj.one_comp _
      simpa only [Hom.one_def,toUnit_unit,Category.id_comp,lift_snd] using h
  rw [hu] at hp
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  rw [unit_anchor c hc]
  exact hp
end LocalDensityMass.KernelCharacterCocycleGroup
