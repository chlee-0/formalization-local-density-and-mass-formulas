import LocalDensityMass.Geometry.Kernel.SchemeKernel.TauCetiSubgroupKernel
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPointsInitial
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedFieldInvariantQuotient

/-! The same whole stage supplies the normal ideal and coinvariants.
Its existing ambient normality is from the whole triangular action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.TriangularLeadingTauCetiExactKernel
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]
local instance kernelGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance kernelHom : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
local instance kernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion q).left := GroupSchemeKernel.inclusion_closed q
variable {N : ℕ}
local instance utGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
variable (d : ℕ)
local instance depthGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance depthHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance depthClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance depthMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance preimageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance preimageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance preimageClosed : IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance intersectionGroup : GrpObj (J).object := (J).group
local instance intersectionHom : IsMonHom (J).inclusion := (J).isMonHom
local instance intersectionClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local notation "jStage" => TriangularLeadingInvariantQuotient.inclusion q f d cs
local instance ambientHom : IsMonHom jStage := CategoryTheory.instIsMonHomComp _ _
local instance ambientClosed : IsClosedImmersion (jStage).left := by
  dsimp only [TriangularLeadingInvariantQuotient.inclusion, Over.comp_left]
  infer_instance
local instance stageAffine : IsAffine (J).object.left := isAffine_of_isAffineHom (jStage).left

variable {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Module.Basis (Fin n) k V) (c : Module.Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
      (x : X ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion q))

/-- The normality theorem fixes the same old quotient group parent. -/
def Comparison : Prop :=
  TauCetiSubgroupKernel.Comparison jStage
    (TriangularLeadingInvariantQuotient.normal q b c ρ ht f hf d cs)

include ht hf in
/-- The old representation and smooth ambient group supply Exactness. -/
theorem comparison : Comparison (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) :=
  TauCetiSubgroupKernel.comparison jStage
    (TriangularLeadingInvariantQuotient.normal q b c ρ ht f hf d cs)

end LocalDensityMass.TriangularLeadingTauCetiExactKernel
