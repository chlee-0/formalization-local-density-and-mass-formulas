import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupMorphism
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueRingBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentInvariants
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentAffineFieldBaseChange

/-! Same component algebra/comparison after arbitrary field extension.
Full tensor coordinates equal group pullback maps and remain faithfully
flat with finite-etale target. Component-quotient identification over the NEW
field and general geometric-component invariance are still separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable (m : ℕ) (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Field extension of same invariant component algebra. -/
abbrev componentFieldAlgebra : Type u := L.invariantComponentAlgebra D m ⊗[κ] K

/-- Field extension of same residue algebra. -/
abbrev residueFieldAlgebra : Type u :=
  letI := L.componentResidueRingAlgebra D m
  L.componentResidueRing D m ⊗[κ] K

local instance componentFieldCommRing : CommRing (L.componentFieldAlgebra D m K) :=
  Algebra.TensorProduct.instCommRing

local instance residueFieldCommRing : CommRing (L.residueFieldAlgebra D m K) := by
  letI := L.componentResidueRingAlgebra D m
  exact Algebra.TensorProduct.instCommRing

def componentFieldAlgebraAlgebra : Algebra K (L.componentFieldAlgebra D m K) :=
  Algebra.TensorProduct.rightAlgebra

def residueFieldAlgebraAlgebra : Algebra K (L.residueFieldAlgebra D m K) := by
  letI := L.componentResidueRingAlgebra D m
  exact Algebra.TensorProduct.rightAlgebra

/-- Same full coordinates survive on every scalar coefficient. -/
def fieldComponentCoordinateMap :
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
    L.componentFieldAlgebra D m K →ₐ[K] L.residueFieldAlgebra D m K := by
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  exact ComponentAffineField.coordinateMap K (L.residueComponentCoordinateMap D m)

theorem fieldComponentCoordinateMap_tmul
    (b : L.invariantComponentAlgebra D m) (a : K) :
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
    L.fieldComponentCoordinateMap D m K (b ⊗ₜ[κ] a) =
      L.residueComponentCoordinateMap D m b ⊗ₜ[κ] a := rfl

/-- Same field target is genuinely finite and etale for every extension κ→K. -/
theorem componentFieldAlgebra_finiteEtale :
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    Module.Finite K (L.componentFieldAlgebra D m K) ∧
      Algebra.Etale K (L.componentFieldAlgebra D m K) := by
  letI := (L.invariantComponentAlgebra_finiteEtale D m).1
  letI := (L.invariantComponentAlgebra_finiteEtale D m).2
  exact ⟨ComponentAffineField.tensor_finite (B := L.invariantComponentAlgebra D m) K,
    ComponentAffineField.tensor_etale (B := L.invariantComponentAlgebra D m) K⟩

/-- Arbitrary-field target group comes from same group pullback. -/
def componentFieldGroup :
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    GrpObj (AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  exact GroupFiberNeighborhood.tensorGroup (A := κ) (L.invariantComponentAlgebra D m) K

/-- Same arbitrary-field group is transported from pullback. -/
def residueFieldGroup :
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
    GrpObj (AffineEtaleReduction.affine (A := K) (L.residueFieldAlgebra D m K)) := by
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  exact GroupFiberNeighborhood.tensorGroup (A := κ) (L.componentResidueRing D m) K

/-- Entire field-change comparison is a group morphism. -/
theorem fieldComponentMap_isMonHom :
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
    letI := L.componentFieldGroup D m K
    letI := L.residueFieldGroup D m K
    IsMonHom (AffineEtaleReduction.affineMap (A := K) (T := L.componentFieldAlgebra D m K)
      (U := L.residueFieldAlgebra D m K) (L.fieldComponentCoordinateMap D m K)) := by
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : IsMonHom (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)) :=
    L.residueComponentGroupMap_isMonHom D m
  exact ComponentAffineField.coordinateMap_isMonHom K (L.residueComponentCoordinateMap D m)

/-- Whole field-change square equals pullback of the comparison.
Both tensor-Spec projections are retained by the comparison isomorphisms. -/
theorem fieldComponentMap_pullback_square :
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.residueComponentGroupMap D m) ≫
        (GroupFiberNeighborhood.tensorOverIso (A := κ) (L.invariantComponentAlgebra D m) K).hom =
      (GroupFiberNeighborhood.tensorOverIso (A := κ) (L.componentResidueRing D m) K).hom ≫
        AffineEtaleReduction.affineMap (A := K) (T := L.componentFieldAlgebra D m K)
      (U := L.residueFieldAlgebra D m K) (L.fieldComponentCoordinateMap D m K) := by
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  exact ComponentAffineField.tensorIso_natural K (L.residueComponentCoordinateMap D m)

/-- Flatness and all prime surjectivity persist under every field change. -/
theorem fieldComponentMap_flat_surjective :
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
    Flat (AffineEtaleReduction.affineMap (A := K) (T := L.componentFieldAlgebra D m K)
      (U := L.residueFieldAlgebra D m K) (L.fieldComponentCoordinateMap D m K)).left ∧
      Surjective (AffineEtaleReduction.affineMap (A := K) (T := L.componentFieldAlgebra D m K)
      (U := L.residueFieldAlgebra D m K) (L.fieldComponentCoordinateMap D m K)).left := by
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : Flat (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)).left :=
    L.residueComponentSchemeMap_flat D m
  letI : Surjective (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)).left :=
    L.residueComponentSchemeMap_surjective D m
  exact ⟨ComponentAffineField.coordinateMap_flat K (L.residueComponentCoordinateMap D m),
    ComponentAffineField.coordinateMap_surjective K (L.residueComponentCoordinateMap D m)⟩

/-- Entire scalar coordinates are genuinely faithfully flat. No flatness input. -/
theorem fieldComponentCoordinateMap_faithfullyFlat :
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentFieldAlgebraAlgebra D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
    letI : Algebra (L.componentFieldAlgebra D m K) (L.residueFieldAlgebra D m K) :=
      (show L.componentFieldAlgebra D m K →+* L.residueFieldAlgebra D m K from
        (L.fieldComponentCoordinateMap D m K).toRingHom).toAlgebra
    letI : Module (L.componentFieldAlgebra D m K) (L.residueFieldAlgebra D m K) :=
      Algebra.toModule
    Module.FaithfullyFlat (L.componentFieldAlgebra D m K) (L.residueFieldAlgebra D m K) := by
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  letI : Flat (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)).left :=
    L.residueComponentSchemeMap_flat D m
  letI : Surjective (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)).left :=
    L.residueComponentSchemeMap_surjective D m
  exact ComponentAffineField.coordinateMap_faithfullyFlat K (L.residueComponentCoordinateMap D m)

/-- The same extended source ring is the tensor fibre of retained carrier
along A→κ→K. No residue-field model or scalar-equivalence input is supplied. -/
def fieldResidueScalarEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : Module A K := Algebra.toModule
    letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
    letI : Algebra K ((L.geometricDilatationStage D m).carrier ⊗[A] K) :=
      Algebra.TensorProduct.rightAlgebra
    L.residueFieldAlgebra D m K ≃ₐ[K]
      (L.geometricDilatationStage D m).carrier ⊗[A] K := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : SMul A K := Algebra.toSMul
  letI : SMul κ K := Algebra.toSMul
  letI : Module A K := Algebra.toModule
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.TensorProduct.leftAlgebra
  letI : SMul κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toSMul
  letI : Module κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toModule
  letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra K ((L.geometricDilatationStage D m).carrier ⊗[A] K) :=
    Algebra.TensorProduct.rightAlgebra
  exact (Algebra.TensorProduct.commRight κ K (L.componentResidueRing D m)).symm.trans
    ((Algebra.TensorProduct.cancelBaseChange A κ K K (L.geometricDilatationStage D m).carrier).trans
      (Algebra.TensorProduct.commRight A K (L.geometricDilatationStage D m).carrier))

/-- All integral/residue/field tensor values are retained after field change. -/
theorem fieldResidueScalarEquiv_tmul (k : κ)
    (r : (L.geometricDilatationStage D m).carrier) (a : K) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : Module A K := Algebra.toModule
    letI := L.componentResidueRingAlgebra D m
    L.fieldResidueScalarEquiv D m K ((k ⊗ₜ[A] r) ⊗ₜ[κ] a) =
      r ⊗ₜ[A] ((algebraMap κ K k) * a) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : SMul A K := Algebra.toSMul
  letI : SMul κ K := Algebra.toSMul
  letI : Module A K := Algebra.toModule
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.TensorProduct.leftAlgebra
  letI : SMul κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toSMul
  letI : Module κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toModule
  letI : Algebra K (L.residueFieldAlgebra D m K) :=
      L.residueFieldAlgebraAlgebra D m K
  letI : Algebra K (L.componentResidueRing D m ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra K ((L.geometricDilatationStage D m).carrier ⊗[A] K) :=
    Algebra.TensorProduct.rightAlgebra
  change (Algebra.TensorProduct.commRight A K (L.geometricDilatationStage D m).carrier)
    ((Algebra.TensorProduct.cancelBaseChange A κ K K (L.geometricDilatationStage D m).carrier)
      (a ⊗ₜ[κ] (k ⊗ₜ[A] r))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def]
  rfl

end LocalDensityMass.BasedLattice
