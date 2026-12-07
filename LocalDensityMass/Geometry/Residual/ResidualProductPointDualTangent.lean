import LocalDensityMass.Geometry.Residual.ResidualProductIdentityDualTangent

/-! All-source-point first-order lifts by translation for the same phi. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [PerfectField K] [Infinite K]

/-- Translation by a GIVEN source K-point propagates the identity
first-order lift. No surjectivity of phi on K-points is assumed. -/
theorem residualProduct_pointDual_preimage :
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    ∀ (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m)
      (p : AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶ L.residualProductTarget D),
      AffineEtaleReduction.affineMap (fstHom κ K K) ≫ p =
        x ≫ L.residualProductMap D m hm →
      ∃ q : AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶ L.componentResidueObject D m,
        AffineEtaleReduction.affineMap (fstHom κ K K) ≫ q = x ∧
        q ≫ L.residualProductMap D m hm = p := by
  classical
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  let X := AffineEtaleReduction.affine (A := κ) K
  let XD := AffineEtaleReduction.affine (A := κ) (DualNumber K)
  let a : X ⟶ XD := AffineEtaleReduction.affineMap (fstHom κ K K)
  let b : XD ⟶ X := AffineEtaleReduction.affineMap (inlAlgHom κ K K)
  let redG : (XD ⟶ L.componentResidueObject D m) →*
      (X ⟶ L.componentResidueObject D m) :=
    { toFun := fun q => a ≫ q
      map_one' := MonObj.comp_one a
      map_mul' := fun q r => MonObj.comp_mul a q r }
  let redH : (XD ⟶ L.residualProductTarget D) →* (X ⟶ L.residualProductTarget D) :=
    { toFun := fun q => a ≫ q
      map_one' := MonObj.comp_one a
      map_mul' := fun q r => MonObj.comp_mul a q r }
  let Fd := L.residualProductPointHom D m hm XD
  let Fk := L.residualProductPointHom D m hm X
  have hab : a ≫ b = 𝟙 X := by
    change AffineEtaleReduction.affineMap (fstHom κ K K) ≫
      AffineEtaleReduction.affineMap (inlAlgHom κ K K) = _
    rw [← AffineEtaleReduction.affineMap_comp]
    have h : (fstHom κ K K).comp (inlAlgHom κ K K) = AlgHom.id κ K := by ext r; rfl
    rw [h]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  intro x p hp
  let q0 : XD ⟶ L.componentResidueObject D m := b ≫ x
  have hq0 : redG q0 = x := by
    change a ≫ (b ≫ x) = x
    rw [← Category.assoc, hab, Category.id_comp]
  have hcomm (q : XD ⟶ L.componentResidueObject D m) : redH (Fd q) = Fk (redG q) := by
    exact (Category.assoc a q (L.residualProductMap D m hm)).symm
  have hp' : redH p = Fk x := hp
  have hcenter : redH ((Fd q0)⁻¹ * p) = 1 := by
    rw [map_mul, map_inv, hcomm, hq0, hp', inv_mul_cancel]
  obtain ⟨q1,hred,himage⟩ := L.residualProduct_identityDual_preimage D m hm K
    ((Fd q0)⁻¹ * p) hcenter
  let qI : XD ⟶ L.componentResidueObject D m := q1
  have hredI : redG qI = 1 := hred
  have himageI : Fd qI = (Fd q0)⁻¹ * p := himage
  refine ⟨q0 * qI, ?_, ?_⟩
  · change redG (q0 * qI) = x
    rw [map_mul, hq0]
    rw [hredI, mul_one]
  · change Fd (q0 * qI) = p
    rw [map_mul]
    rw [himageI]
    exact mul_inv_cancel_left _ _

end LocalDensityMass.BasedLattice
