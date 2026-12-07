import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingAlgebra
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates
import LocalDensityMass.Geometry.Smoothening.AffineHopfRepresentation

/-! Represented group on the abelian characteristic-two restricted
 enveloping algebra. Whole Hopf laws are proved on its linear generators. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.FrobeniusEnvelopingGroup
open FrobeniusEnvelopingAlgebra
universe u
variable (k M : Type u) [Field k] [CharP k 2] [AddCommGroup M] [Module k M] (F : M →+ M)

def deltaLinear : M →ₗ[k] Coordinate k M F ⊗[k] Coordinate k M F :=
  (Algebra.TensorProduct.includeRight.toLinearMap.comp (generator k M F)) +
    (Algebra.TensorProduct.includeLeft.toLinearMap.comp (generator k M F))

theorem deltaLinear_frobenius (m : M) :
    deltaLinear k M F (F m) = deltaLinear k M F m ^ 2 := by
  change 1 ⊗ₜ[k] generator k M F (F m) + generator k M F (F m) ⊗ₜ[k] 1 =
    (1 ⊗ₜ[k] generator k M F m + generator k M F m ⊗ₜ[k] 1)^2
  rw [generator_frobenius]
  have hs := _root_.add_sq (1 ⊗ₜ[k] generator k M F m : Coordinate k M F ⊗[k] Coordinate k M F)
    (generator k M F m ⊗ₜ[k] 1)
  rw [hs]
  simp only [Algebra.TensorProduct.tmul_pow,one_pow,
    PrimitiveFrobeniusCoordinates.two_eq_zero k (Coordinate k M F ⊗[k] Coordinate k M F),zero_mul,add_zero]

def delta : Coordinate k M F →ₐ[k] Coordinate k M F ⊗[k] Coordinate k M F :=
  FrobeniusEnvelopingAlgebra.lift (k := k) (T := Coordinate k M F ⊗[k] Coordinate k M F) F (deltaLinear k M F) (deltaLinear_frobenius k M F)

theorem delta_generator (m : M) : delta k M F (generator k M F m) =
    1 ⊗ₜ[k] generator k M F m + generator k M F m ⊗ₜ[k] 1 :=
  by
    rw [delta,FrobeniusEnvelopingAlgebra.lift_generator]
    rfl

def epsilon : Coordinate k M F →ₐ[k] k := FrobeniusEnvelopingAlgebra.lift (k := k) F (0 : M →ₗ[k] k) (by intro m; simp)

theorem epsilon_generator (m : M) : epsilon k M F (generator k M F m) = 0 :=
  by simp [epsilon,FrobeniusEnvelopingAlgebra.lift_generator]

theorem counit_left :
    (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := Coordinate k M F) (epsilon k M F))
      (AlgHom.id k (Coordinate k M F))).comp (delta k M F) = AlgHom.id k (Coordinate k M F) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k) F
  intro m
  simp [AlgHom.comp_apply,delta_generator,epsilon_generator,ComponentAlgebra.pointOne,
    Algebra.TensorProduct.productMap_apply_tmul]

theorem counit_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k (Coordinate k M F))
      (ComponentAlgebra.pointOne (T := Coordinate k M F) (epsilon k M F))).comp (delta k M F) = AlgHom.id k (Coordinate k M F) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k) F
  intro m
  simp [AlgHom.comp_apply,delta_generator,epsilon_generator,ComponentAlgebra.pointOne,
    Algebra.TensorProduct.productMap_apply_tmul]

/-- In characteristic two the inverse is the identity on the entire algebra. -/
theorem antipode :
    (Algebra.TensorProduct.productMap (AlgHom.id k (Coordinate k M F))
      (AlgHom.id k (Coordinate k M F))).comp (delta k M F) =
      ComponentAlgebra.pointOne (T := Coordinate k M F) (epsilon k M F) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k) F
  intro m
  simp only [AlgHom.comp_apply,delta_generator,map_add,
    Algebra.TensorProduct.productMap_apply_tmul,AlgHom.id_apply,map_one,one_mul,mul_one,
    ComponentAlgebra.pointOne,epsilon_generator,map_zero]
  rw [← two_mul,PrimitiveFrobeniusCoordinates.two_eq_zero k (Coordinate k M F),zero_mul]

theorem coassociativity :
    (Algebra.TensorProduct.map (delta k M F) (AlgHom.id k (Coordinate k M F))).comp (delta k M F) =
      (Algebra.TensorProduct.assoc k k k (Coordinate k M F) (Coordinate k M F) (Coordinate k M F)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k (Coordinate k M F)) (delta k M F)).comp (delta k M F)) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k)
    (T := (Coordinate k M F ⊗[k] Coordinate k M F) ⊗[k] Coordinate k M F) F
  intro m
  simp [AlgHom.comp_apply,delta_generator,Algebra.TensorProduct.map_tmul,
    TensorProduct.tmul_add,TensorProduct.add_tmul,Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.assoc_symm_tmul,add_assoc]

/-- No group hypothesis is an input: all laws above supply the constructor. -/
def group : GrpObj (AffineEtaleReduction.affine (A := k) (Coordinate k M F)) :=
  AffineHopfRepresentation.group _ (delta k M F) (epsilon k M F) (AlgHom.id k _)
    (counit_left k M F) (counit_right k M F) (antipode k M F) (coassociativity k M F)

theorem group_unit :
    letI := group k M F
    (η[AffineEtaleReduction.affine (A := k) (Coordinate k M F)]).left =
      Spec.map (CommRingCat.ofHom (epsilon k M F).toRingHom) :=
  AffineHopfRepresentation.group_unit _ _ _ _ (counit_left k M F) (counit_right k M F)
    (antipode k M F) (coassociativity k M F)

theorem group_multiplication_tensor :
    letI := group k M F
    ComponentAffine.tensorComparison (Coordinate k M F) ≫
      μ[AffineEtaleReduction.affine (A := k) (Coordinate k M F)] = AffineEtaleReduction.affineMap (delta k M F) :=
  AffineHopfRepresentation.group_multiplication_tensor _ _ _ _ (counit_left k M F) (counit_right k M F)
    (antipode k M F) (coassociativity k M F)

end LocalDensityMass.FrobeniusEnvelopingGroup
