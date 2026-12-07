import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingGroup

/-! Hopf structure on the same restricted enveloping quotient. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingHopf
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingGroup
universe u
variable (k M : Type u) [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M)

theorem delta_coassoc :
    (Algebra.TensorProduct.assoc k k k (Coordinate k M F) (Coordinate k M F)
      (Coordinate k M F)).toAlgHom.comp
      ((Algebra.TensorProduct.map (delta k M F) (AlgHom.id k _)).comp (delta k M F)) =
      (Algebra.TensorProduct.map (AlgHom.id k _) (delta k M F)).comp (delta k M F) := by
  apply AlgHom.ext
  intro x
  have h := AlgHom.congr_fun (coassociativity k M F) x
  exact (congrArg (Algebra.TensorProduct.assoc k k k (Coordinate k M F)
    (Coordinate k M F) (Coordinate k M F)) h).trans
      ((Algebra.TensorProduct.assoc k k k (Coordinate k M F)
        (Coordinate k M F) (Coordinate k M F)).apply_symm_apply _)

theorem delta_left_counit :
    (Algebra.TensorProduct.map (epsilon k M F) (AlgHom.id k _)).comp (delta k M F) =
      (Algebra.TensorProduct.lid k (Coordinate k M F)).symm.toAlgHom := by
  apply hom_ext (k := k) F
  intro x
  simp [AlgHom.comp_apply,delta_generator,epsilon_generator,
    Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.lid_symm_apply]

theorem delta_right_counit :
    (Algebra.TensorProduct.map (AlgHom.id k _) (epsilon k M F)).comp (delta k M F) =
      (Algebra.TensorProduct.rid k k (Coordinate k M F)).symm.toAlgHom := by
  apply hom_ext (k := k) F
  intro x
  simp [AlgHom.comp_apply,delta_generator,epsilon_generator,
    Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.rid_symm_apply]

def bialgebra : Bialgebra k (Coordinate k M F) :=
  Bialgebra.ofAlgHom (delta k M F) (epsilon k M F)
    (delta_coassoc k M F) (delta_left_counit k M F) (delta_right_counit k M F)

theorem id_antipode :
    (Algebra.TensorProduct.lift (AlgHom.id k (Coordinate k M F)) (AlgHom.id k _)
      (fun _ _ => Commute.all _ _)).comp (delta k M F) =
      (Algebra.ofId k (Coordinate k M F)).comp (epsilon k M F) := by
  apply hom_ext (k := k) F
  intro x
  simp only [AlgHom.comp_apply,delta_generator,map_add,
    Algebra.TensorProduct.lift_tmul,AlgHom.id_apply,map_one,one_mul,mul_one,
    epsilon_generator,map_zero]
  rw [← two_mul,PrimitiveFrobeniusCoordinates.two_eq_zero k (Coordinate k M F),zero_mul]

/-- The antipode is the identity, as required in characteristic two. -/
def hopf : HopfAlgebra k (Coordinate k M F) := by
  letI := bialgebra k M F
  exact HopfAlgebra.ofAlgHom (AlgHom.id k _) (id_antipode k M F) (id_antipode k M F)

local instance : HopfAlgebra k (Coordinate k M F) := hopf k M F

theorem comul_eq : Bialgebra.comulAlgHom k (Coordinate k M F) = delta k M F := rfl

theorem counit_eq : Bialgebra.counitAlgHom k (Coordinate k M F) = epsilon k M F := rfl

theorem primitive_iff (x : Coordinate k M F) : Bialgebra.IsPrimitiveElem k x ↔
    delta k M F x = 1 ⊗ₜ[k] x + x ⊗ₜ[k] 1 :=
  Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul

end LocalDensityMass.FrobeniusEnvelopingHopf
