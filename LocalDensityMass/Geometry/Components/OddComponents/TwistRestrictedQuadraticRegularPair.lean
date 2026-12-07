import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelGroupCore
import LocalDensityMass.Geometry.Components.OddComponents.AuxiliaryPlaneTwist

/-! The regular action pair over the quadratic residue scalars. -/

noncomputable section

open CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u v

/-- The action and second-point projection after adjoining a scalar factor. -/
def scalarActionPair {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {G X : C} (B : C) (a : G ⊗ X ⟶ X) : G ⊗ (B ⊗ X) ⟶ B ⊗ (X ⊗ X) :=
  lift (snd _ _ ≫ fst _ _) (lift ((𝟙 G ⊗ₘ snd B X) ≫ a) (snd _ _ ≫ snd _ _))

private def scalarRegularPairIso {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (B G : C) [GrpObj G] : G ⊗ (B ⊗ G) ≅ B ⊗ (G ⊗ G) where
  hom := lift (snd _ _ ≫ fst _ _)
    (lift (fst _ _ * (snd _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
  inv := lift ((snd _ _ ≫ fst _ _) * (snd _ _ ≫ snd _ _)⁻¹)
    (lift (fst _ _) (snd _ _ ≫ snd _ _))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, lift_snd_assoc, lift_snd,
        MonObj.comp_mul, GrpObj.comp_inv, Category.id_comp, mul_inv_cancel_right]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_snd_assoc, lift_fst, lift_snd, lift_fst_assoc,
          Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, lift_fst_assoc, lift_snd_assoc, Category.id_comp]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_snd_assoc, lift_fst_assoc, lift_snd, lift_fst,
          MonObj.comp_mul, Category.id_comp, inv_mul_cancel_right]

private theorem scalarRegularPairIso_hom {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (B G : C) [GrpObj G] :
    (scalarRegularPairIso B G).hom = scalarActionPair B μ[G] := by
  simp only [scalarRegularPairIso, scalarActionPair, Hom.mul_def,
    ← lift_fst_comp_snd_comp (𝟙 G) (snd B G), Category.comp_id]

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "Bκ" => TwistRing τ ⊗[A] κ
local notation "G" => BasedLattice.identityKernelObject M D m

/-- The regular pair for the identity group and the quadratic residue scalar scheme. -/
def twistRestrictedQuadraticRegularPair :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj G := (M).identityKernelGroup D m
  scalarRegularPairIso (affine (A := κ) Bκ) G

/-- The forward map retains the action and second projection. -/
def twistRestrictedQuadraticRegularPairHom :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj G := (M).identityKernelGroup D m
  scalarRegularPairIso_hom (affine (A := κ) Bκ) G

end LocalDensityMass.BasedLattice
