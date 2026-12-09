import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineSchemeCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSchemeGroup

/-! Same target GrpObj operations agree with retained unit/inverse/product. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory componentAlgebraPointGroup

/-- The prior unit is a terminal-to-target map over κ. -/
def componentTargetUnitOver (m : ℕ) :
    𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶ L.componentTargetObject D m :=
  Over.homMk (L.invariantComponentUnit D m) (L.invariantComponentUnit_structure D m)

/-- Constructed target GrpObj has same entire unit map. -/
theorem componentTargetGroup_unit (m : ℕ) :
    letI := L.componentTargetGroup D m
    (η[L.componentTargetObject D m]).left = L.invariantComponentUnit D m := by
  letI := L.componentTargetGroup D m
  have h : η[L.componentTargetObject D m] = L.componentTargetUnitOver D m := by
    apply (L.componentSchemeRepresented D m).homEquiv.injective
    change (L.componentSchemeRepresented D m).homEquiv
      ((L.componentSchemeRepresented D m).homEquiv.symm 1) = _
    rw [Equiv.apply_symm_apply]
    change ComponentAlgebra.pointOne (L.invariantComponentCounit D m) =
      NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) _
        (L.componentTargetUnitOver D m)
    apply AlgHom.ext
    intro b
    have hp := congrArg (fun f : CommRingCat.of (L.invariantComponentAlgebra D m) ⟶
      NaiveOrthogonal.globalRing (𝟙_ (Over (NaiveOrthogonal.Base (A := κ)))) => f b)
      (NaiveOrthogonal.globalHomEquiv_spec_comp (Spec (.of κ))
        (.of (L.invariantComponentAlgebra D m)) (.of κ) (𝟙 _)
        (CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom))
    change NaiveOrthogonal.globalHomEquiv (Spec (.of κ))
        (.of (L.invariantComponentAlgebra D m))
          (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom)) b =
      NaiveOrthogonal.globalHomEquiv (Spec (.of κ)) (.of κ) (𝟙 _)
        (L.invariantComponentCounit D m b) at hp
    change NaiveOrthogonal.globalHomEquiv (Spec (.of κ)) (.of κ) (𝟙 _)
        (L.invariantComponentCounit D m b) =
      NaiveOrthogonal.globalHomEquiv (Spec (.of κ))
        (.of (L.invariantComponentAlgebra D m))
        (Spec.map (CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom)) b
    exact hp.symm.trans (congrArg
      (fun f => NaiveOrthogonal.globalHomEquiv (Spec (.of κ))
        (.of (L.invariantComponentAlgebra D m)) f b)
      (Category.id_comp _))
  exact congrArg (fun f => f.left) h

/-- Constructed target GrpObj has same entire inverse scheme map. -/
theorem componentTargetGroup_inverse (m : ℕ) :
    letI := L.componentTargetGroup D m
    (ι[L.componentTargetObject D m]).left =
      (L.invariantComponentInverseIso D m).hom := by
  letI := L.componentTargetGroup D m
  have h : ι[L.componentTargetObject D m] =
      AffineEtaleReduction.affineMap (L.invariantComponentInverse D m).toAlgHom := by
    apply (L.componentSchemeRepresented D m).homEquiv.injective
    change (L.componentSchemeRepresented D m).homEquiv
      ((L.componentSchemeRepresented D m).homEquiv.symm
        ((L.componentSchemeRepresented D m).homEquiv (𝟙 _))⁻¹) = _
    rw [Equiv.apply_symm_apply]
    change (NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) _ (𝟙 _)).comp
      (L.invariantComponentInverse D m).toAlgHom =
      NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) _
        (AffineEtaleReduction.affineMap (L.invariantComponentInverse D m).toAlgHom)
    have hi := ComponentAffine.coordinates_spec_comp (L.invariantComponentAlgebra D m)
        (L.invariantComponentAlgebra D m) (L.componentTargetObject D m) (𝟙 _)
        (L.invariantComponentInverse D m).toAlgHom
    exact hi.symm.trans (congrArg
      (NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m)
        (L.componentTargetObject D m))
      (Category.id_comp (AffineEtaleReduction.affineMap
        (L.invariantComponentInverse D m).toAlgHom)))
  exact congrArg (fun f => f.left) h

/-- The target multiplication under literal tensor-Spec comparison retains δ. -/
theorem componentTargetGroup_multiplication_tensor (m : ℕ) :
    letI := L.componentTargetGroup D m
    ComponentAffine.tensorComparison (L.invariantComponentAlgebra D m) ≫
      μ[L.componentTargetObject D m] =
    AffineEtaleReduction.affineMap (L.invariantComponentComultiplication D m) := by
  letI := L.componentTargetGroup D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  apply ComponentAffine.multiplication_tensor (k := κ) (L.invariantComponentAlgebra D m)
    (L.invariantComponentComultiplication D m)
  exact L.componentSchemePoints_mul D m _

/-- Constructed target GrpObj has same entire retained multiplication scheme map. -/
theorem componentTargetGroup_multiplication (m : ℕ) :
    letI := L.componentTargetGroup D m
    (μ[L.componentTargetObject D m]).left = L.invariantComponentMultiplication D m := by
  letI := L.componentTargetGroup D m
  let B := L.invariantComponentAlgebra D m
  have h := congrArg (fun f => f.left) (L.componentTargetGroup_multiplication_tensor D m)
  change (pullbackSpecIso κ B B).inv ≫ (μ[L.componentTargetObject D m]).left =
    Spec.map (CommRingCat.ofHom (L.invariantComponentComultiplication D m).toRingHom) at h
  apply (cancel_epi (pullbackSpecIso κ B B).inv).mp
  change (pullbackSpecIso κ B B).inv ≫ (μ[L.componentTargetObject D m]).left =
    (pullbackSpecIso κ B B).inv ≫ ((pullbackSpecIso κ B B).hom ≫
      Spec.map (CommRingCat.ofHom (L.invariantComponentComultiplication D m).toRingHom))
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact h

/-- Same Over-κ multiplication is the categorical group operation. -/
theorem componentTargetGroup_multiplicationOver (m : ℕ) :
    letI := L.componentTargetGroup D m
    μ[L.componentTargetObject D m] = L.invariantComponentMultiplicationOver D m := by
  letI := L.componentTargetGroup D m
  apply Over.OverMorphism.ext
  exact L.componentTargetGroup_multiplication D m

end LocalDensityMass.BasedLattice
