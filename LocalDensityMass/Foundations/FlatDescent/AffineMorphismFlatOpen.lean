import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts
import LocalDensityMass.Foundations.FlatDescent.AffineBasicOpenFlatness
import LocalDensityMass.Lattice.LocalizedStandardBasis
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! An nonempty flat target open for an affine finite-type morphism.
The target can be nonaffine and has no group structure. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Topology
universe u
namespace LocalDensityMass.AffineMorphismFlatOpen

/-- Separatedness of the target and affineness of the source suffice. -/
theorem map_affine {k : Type u} [Field k]
    {G Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine G.left]
    [IsSeparated Y.hom] (f : G ⟶ Y) : IsAffineHom f.left := by
  letI : IsAffineHom G.hom := isAffineHom_of_isAffine G.hom
  haveI : IsAffineHom (f.left ≫ Y.hom) := by rw [f.w];infer_instance
  exact IsAffineHom.of_comp f.left Y.hom

/-- Finite type over the locally Noetherian target gives local FP. -/
theorem finitePresentation {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] : LocallyOfFinitePresentation f := by
  constructor
  intro U hU V hV e
  letI : IsNoetherianRing Γ(Y,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  algebraize [(f.appLE U V e).hom]
  exact (Algebra.FinitePresentation.of_finiteType (R := Γ(Y,U)) (A := Γ(X,V))).mp
    (f.finiteType_appLE hU hV e)

/-- Integral chart/denominator/basis give flatness on its entire preimage. -/
theorem nonempty_flat_open {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] [LocallyOfFiniteType f]
    [IsNoetherian Y] [IsReduced Y] [Nonempty Y] :
    ∃ W : Y.Opens, (W : Set Y).Nonempty ∧ Flat (pullback.fst W.ι f) := by
  obtain ⟨V,_,hI,hD,hN⟩ := IntegralAffineTarget.exists_domain Y
  letI := hD
  letI := hN
  let B : Type u := Γ(Y,V.1)
  let R : Type u := Γ(X,f ⁻¹ᵁ V.1)
  have hA : IsAffineOpen (f ⁻¹ᵁ V.1) := IsAffineHom.isAffine_preimage _ V.2
  letI : Algebra B R := (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  letI : Algebra.FiniteType B R := RingHom.finiteType_algebraMap.mp
    (f.finiteType_appLE V.2 hA le_rfl)
  obtain ⟨g,o,hdata⟩ := LocalizedStandardBasis.own_basis B R (FractionRing B)
  letI := o
  obtain ⟨_,_,s,p,a,ha,_,_,_,_,_,_,_,_,_,_,Q,_,_,_,_,_,_,_,_,b,_,_,hFlat⟩ := hdata
  have hW : (Y.basicOpen a : Set Y).Nonempty := by
    by_contra he
    exact ha ((basicOpen_eq_bot_iff a).mp
      ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp he))
  exact ⟨_,hW,AffineBasicOpenFlatness.flat_basicOpen_pullback f V.2 hA a hFlat⟩
end LocalDensityMass.AffineMorphismFlatOpen
