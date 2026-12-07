import LocalDensityMass.Foundations.Smoothness.EtaleStagePoints
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.WholeRhoFibre

/-! Finite-etale isometries give formal units in the whole rho fibre. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]

/-- The first-coordinate-one formal element uses the stable preimage. -/
def etaleFormalMonoid (p : NaiveOrthogonal.Point L.gram O) :
    L.unitMonoid D O :=
  L.unitMonoidPoint D O (L.etaleStableTensor D O p)

/-- The whole formal element has the same forward matrix. -/
theorem etaleFormalMonoid_matrix (p : NaiveOrthogonal.Point L.gram O) :
    L.unitMonoidMatrix D O (L.etaleFormalMonoid D O p)=p.matrix := by
  rw [L.unitMonoidMatrix_coordinates D O]
  change 1+L.stableTensorMatrix D O (L.etaleStableTensor D O p)=p.matrix
  rw [L.etaleStableTensor_matrix D O]
  abel

/-- Both stored inverse arrays give a two-sided formal unit. -/
def etaleFormalUnit (p : NaiveOrthogonal.Point L.gram O) :
    (L.unitMonoid D O)ˣ where
  val := L.etaleFormalMonoid D O p
  inv := L.etaleFormalMonoid D O (NaiveOrthogonal.Point.inv L.gram p)
  val_inv := by
    apply L.unitMonoidMatrix_injective D O
    calc
      _ = L.unitMonoidMatrix D O (L.etaleFormalMonoid D O p) *
          L.unitMonoidMatrix D O
            (L.etaleFormalMonoid D O (NaiveOrthogonal.Point.inv L.gram p)) :=
        (L.unitMonoidMatrix D O).map_mul' _ _
      _ = 1 := by
        rw [L.etaleFormalMonoid_matrix D O,
          L.etaleFormalMonoid_matrix D O]
        exact p.mul_inverse
      _ = _ := (L.unitMonoidMatrix D O).toOneHom.map_one'.symm
  inv_val := by
    apply L.unitMonoidMatrix_injective D O
    calc
      _ = L.unitMonoidMatrix D O
          (L.etaleFormalMonoid D O (NaiveOrthogonal.Point.inv L.gram p)) *
          L.unitMonoidMatrix D O (L.etaleFormalMonoid D O p) :=
        (L.unitMonoidMatrix D O).map_mul' _ _
      _ = 1 := by
        rw [L.etaleFormalMonoid_matrix D O,
          L.etaleFormalMonoid_matrix D O]
        exact p.inverse_mul
      _ = _ := (L.unitMonoidMatrix D O).toOneHom.map_one'.symm

/-- No radical is taken: the entire Htilde-valued rho difference is zero. -/
theorem etaleFormalUnit_rho_zero (p : NaiveOrthogonal.Point L.gram O) :
    L.stableTensorRhoDifference D O (L.etaleFormalUnit D O p).val.val.snd=0 := by
  change L.stableTensorRhoDifference D O (L.etaleStableTensor D O p)=0
  apply L.stableFormsTensorMatrix_injective D O
  rw [map_zero,L.stableTensorRhoDifference_matrix D O,
    L.etaleStableTensor_matrix D O]
  rw [show (1:Matrix (Fin n) (Fin n) O)+(p.matrix-1)=p.matrix from by abel,p.gram_eq,sub_self]

/-- The complete quotient dictionary constructs a whole fibre algebra point. -/
def etaleWholeRhoPoint (p : NaiveOrthogonal.Point L.gram O) :
    L.wholeRhoFibreRing D →ₐ[A] O :=
  (L.wholeRhoFibrePointEquiv D O).symm
    ⟨L.etaleFormalUnit D O p,L.etaleFormalUnit_rho_zero D O p⟩

/-- Its entire formal unit is the two-sided unit, including its inverse. -/
theorem etaleWholeRhoPoint_unit (p : NaiveOrthogonal.Point L.gram O) :
    (L.wholeRhoFibrePointEquiv D O (L.etaleWholeRhoPoint D O p)).val=
      L.etaleFormalUnit D O p :=
  congrArg Subtype.val ((L.wholeRhoFibrePointEquiv D O).apply_symm_apply _)

/-- The forward matrix is recovered from the whole fibre point. -/
theorem etaleWholeRhoPoint_matrix (p : NaiveOrthogonal.Point L.gram O) :
    L.unitMonoidMatrix D O
      (L.wholeRhoFibrePointEquiv D O (L.etaleWholeRhoPoint D O p)).val.val=
        p.matrix := by
  rw [L.etaleWholeRhoPoint_unit D O]
  exact L.etaleFormalMonoid_matrix D O p
/-- The same complete point also recovers the stored inverse matrix. -/
theorem etaleWholeRhoPoint_inverse_matrix (p : NaiveOrthogonal.Point L.gram O) :
    L.unitMonoidMatrix D O
      ((L.wholeRhoFibrePointEquiv D O (L.etaleWholeRhoPoint D O p)).val⁻¹).val=
        p.inverse := by
  rw [L.etaleWholeRhoPoint_unit D O]
  exact L.etaleFormalMonoid_matrix D O (NaiveOrthogonal.Point.inv L.gram p)
end LocalDensityMass.BasedLattice
