import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisUniversal
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentCoordinates
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentHopf

/-! Universal finite-etale factors for same residue field full kernel and U.
All coordinate preimages and factor group laws are constructed internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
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
local instance universalFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance universalReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance universalFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance universalFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance universalReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance universalReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

local instance universalFullTargetGroup : GrpObj (L.kernelComponentInvariantScheme D m hm) := L.kernelComponentTargetGroup D m hm
local instance universalReducedTargetGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm

/-- Every finite-etale κ algebra map from the same full categorical kernel has a unique
whole coordinate factor through its retained invariant algebra. -/
theorem kernelComponentFiniteEtale_existsUnique (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (φ : T →ₐ[κ] NaiveOrthogonal.globalRing (L.residualKernelObject D m hm)) :
    ∃! ψ : T →ₐ[κ] L.kernelComponentInvariantAlgebra D m hm,
      (L.kernelComponentCoordinates D m hm).comp ψ = φ :=
  ComponentGalois.finiteEtale_existsUnique_factor (K := AlgebraicClosure κ) _ T φ

/-- The κ full categorical kernel projection universally factors every
map to a finite-etale affine target. -/
theorem kernelComponentAffine_existsUnique {T : Type u}
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (f : L.residualKernelObject D m hm ⟶ AffineEtaleReduction.affine (A := κ) T) :
    ∃! g : L.kernelComponentInvariantScheme D m hm ⟶ AffineEtaleReduction.affine (A := κ) T,
      L.kernelComponentProjection D m hm ≫ g = f :=
  ComponentGalois.affine_existsUnique_factor (K := AlgebraicClosure κ) _ f

/-- Finite target geometry and geometric etaleness derive the universal
scheme factor for same full categorical kernel. No affine/model certificate is supplied. -/
theorem kernelComponentScheme_existsUnique
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (f : L.residualKernelObject D m hm ⟶ H) :
    ∃! g : L.kernelComponentInvariantScheme D m hm ⟶ H,
      L.kernelComponentProjection D m hm ≫ g = f :=
  ComponentGalois.scheme_existsUnique_factor (K := AlgebraicClosure κ) _ H hH f

/-- Every finite-etale affine group map from same full categorical kernel has
a unique group factor. No group-factor law is received. -/
theorem kernelComponentAffine_group_existsUnique {T : Type u}
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    [GrpObj (AffineEtaleReduction.affine (A := κ) T)]
    (f : L.residualKernelObject D m hm ⟶ AffineEtaleReduction.affine (A := κ) T)
    [IsMonHom f] :
    ∃! g : L.kernelComponentInvariantScheme D m hm ⟶ AffineEtaleReduction.affine (A := κ) T,
      L.kernelComponentProjection D m hm ≫ g = f ∧ IsMonHom g :=
  ComponentGalois.affine_group_existsUnique_factor (K := AlgebraicClosure κ) _ f

/-- Every finite-etale group scheme map from same full categorical kernel
factors uniquely through its same κ component group projection. -/
theorem kernelComponentScheme_group_existsUnique
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom] [GrpObj H]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (f : L.residualKernelObject D m hm ⟶ H) [IsMonHom f] :
    ∃! g : L.kernelComponentInvariantScheme D m hm ⟶ H,
      L.kernelComponentProjection D m hm ≫ g = f ∧ IsMonHom g :=
  ComponentGalois.scheme_group_existsUnique_factor (K := AlgebraicClosure κ) _ H hH f

/-- Every finite-etale κ algebra map from the same U has a unique
whole coordinate factor through its retained invariant algebra. -/
theorem reducedKernelComponentFiniteEtale_existsUnique (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (φ : T →ₐ[κ] NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) :
    ∃! ψ : T →ₐ[κ] L.reducedKernelComponentInvariantAlgebra D m hm,
      (L.reducedKernelComponentCoordinates D m hm).comp ψ = φ :=
  ComponentGalois.finiteEtale_existsUnique_factor (K := AlgebraicClosure κ) _ T φ

/-- The κ U projection universally factors every
map to a finite-etale affine target. -/
theorem reducedKernelComponentAffine_existsUnique {T : Type u}
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (f : L.residualReducedKernelObject D m hm ⟶ AffineEtaleReduction.affine (A := κ) T) :
    ∃! g : L.reducedKernelComponentInvariantScheme D m hm ⟶ AffineEtaleReduction.affine (A := κ) T,
      L.reducedKernelComponentProjection D m hm ≫ g = f :=
  ComponentGalois.affine_existsUnique_factor (K := AlgebraicClosure κ) _ f

/-- Finite target geometry and geometric etaleness derive the universal
scheme factor for same U. No affine/model certificate is supplied. -/
theorem reducedKernelComponentScheme_existsUnique
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (f : L.residualReducedKernelObject D m hm ⟶ H) :
    ∃! g : L.reducedKernelComponentInvariantScheme D m hm ⟶ H,
      L.reducedKernelComponentProjection D m hm ≫ g = f :=
  ComponentGalois.scheme_existsUnique_factor (K := AlgebraicClosure κ) _ H hH f

/-- Every finite-etale affine group map from same U has
a unique group factor. No group-factor law is received. -/
theorem reducedKernelComponentAffine_group_existsUnique {T : Type u}
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    [GrpObj (AffineEtaleReduction.affine (A := κ) T)]
    (f : L.residualReducedKernelObject D m hm ⟶ AffineEtaleReduction.affine (A := κ) T)
    [IsMonHom f] :
    ∃! g : L.reducedKernelComponentInvariantScheme D m hm ⟶ AffineEtaleReduction.affine (A := κ) T,
      L.reducedKernelComponentProjection D m hm ≫ g = f ∧ IsMonHom g :=
  ComponentGalois.affine_group_existsUnique_factor (K := AlgebraicClosure κ) _ f

/-- Every finite-etale group scheme map from same U
factors uniquely through its same κ component group projection. -/
theorem reducedKernelComponentScheme_group_existsUnique
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom] [GrpObj H]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (f : L.residualReducedKernelObject D m hm ⟶ H) [IsMonHom f] :
    ∃! g : L.reducedKernelComponentInvariantScheme D m hm ⟶ H,
      L.reducedKernelComponentProjection D m hm ≫ g = f ∧ IsMonHom g :=
  ComponentGalois.scheme_group_existsUnique_factor (K := AlgebraicClosure κ) _ H hH f

/-- The same-κ invariant target represents the finite-etale quotient
Hom functor of the full categorical kernel. -/
def kernelComponentSchemeHomEquiv
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale) :
    (L.kernelComponentInvariantScheme D m hm ⟶ H) ≃ (L.residualKernelObject D m hm ⟶ H) :=
  ComponentGalois.schemeHomEquiv (K := AlgebraicClosure κ) _ H hH

/-- The representing equivalence uses literally the retained projection. -/
theorem kernelComponentSchemeHomEquiv_apply
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (g : L.kernelComponentInvariantScheme D m hm ⟶ H) :
    L.kernelComponentSchemeHomEquiv D m hm H hH g =
      L.kernelComponentProjection D m hm ≫ g := rfl

/-- The same-κ invariant target represents the finite-etale quotient
Hom functor of the U. -/
def reducedKernelComponentSchemeHomEquiv
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale) :
    (L.reducedKernelComponentInvariantScheme D m hm ⟶ H) ≃ (L.residualReducedKernelObject D m hm ⟶ H) :=
  ComponentGalois.schemeHomEquiv (K := AlgebraicClosure κ) _ H hH

/-- The representing equivalence uses literally the retained projection. -/
theorem reducedKernelComponentSchemeHomEquiv_apply
    (H : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite H.hom]
    (hH : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
      {V : H.left.Opens} (_ : IsAffineOpen V) (e : V ≤ H.hom ⁻¹ᵁ U),
      (H.hom.appLE U V e).hom.Etale)
    (g : L.reducedKernelComponentInvariantScheme D m hm ⟶ H) :
    L.reducedKernelComponentSchemeHomEquiv D m hm H hH g =
      L.reducedKernelComponentProjection D m hm ≫ g := rfl

end LocalDensityMass.BasedLattice
