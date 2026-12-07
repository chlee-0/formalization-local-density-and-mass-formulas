import LocalDensityMass.Invariants.UnitDeterminant
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticScalarExtension

/-! Direct scalar maps on the same non-unital tensor and its unitization. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  {R S : Type u} [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
local instance : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A

/-- Direct scalar extension of the product. No identity inside Ttilde is used. -/
theorem stableTensor_mul_natural (f : R →ₐ[A] S)
    (X Y : R ⊗[A] L.stableEnd D) :
    ScalarExtension.map f (X*Y)=ScalarExtension.map f X*ScalarExtension.map f Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [zero_mul,map_zero]
  | add X Z hX hZ => simp only [add_mul,map_add,hX,hZ]
  | tmul r X =>
    induction Y using TensorProduct.induction_on with
    | zero => simp only [mul_zero,map_zero]
    | add Y Z hY hZ => simp only [mul_add,map_add,hY,hZ]
    | tmul s Y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,ScalarExtension.map_tmul]
      exact congrArg (fun z : S => z ⊗ₜ[A] (X*Y)) (map_mul f r s)

/-- The unitization scalar map keeps both components and their A-actions. -/
def unitizationScalarMap (f : R →ₐ[A] S) :
    Unitization R (R ⊗[A] L.stableEnd D) →+*
      Unitization S (S ⊗[A] L.stableEnd D) where
  toFun g := Unitization.mk (f g.fst,ScalarExtension.map f g.snd)
  map_zero' := by
    apply Unitization.toProd_injective
    exact Prod.ext f.map_zero (map_zero (ScalarExtension.map f))
  map_one' := by
    apply Unitization.toProd_injective
    exact Prod.ext f.map_one (map_zero (ScalarExtension.map f))
  map_add' g h := by
    apply Unitization.toProd_injective
    exact Prod.ext (f.map_add g.fst h.fst) ((ScalarExtension.map f).map_add g.snd h.snd)
  map_mul' g h := by
    apply Unitization.toProd_injective
    apply Prod.ext
    · exact f.map_mul g.fst h.fst
    · change ScalarExtension.map f (g.fst • h.snd+h.fst • g.snd+g.snd*h.snd)=_
      rw [map_add,map_add,ScalarExtension.map_smul,ScalarExtension.map_smul,
        L.stableTensor_mul_natural D f]
      rfl

/-- Scalar projection of the unitization map. -/
theorem unitizationScalarMap_fst (f : R →ₐ[A] S)
    (g : Unitization R (R ⊗[A] L.stableEnd D)) :
    (L.unitizationScalarMap D f g).fst=f g.fst := rfl

/-- Ttilde tensor component of the scalar map. -/
theorem unitizationScalarMap_snd (f : R →ₐ[A] S)
    (g : Unitization R (R ⊗[A] L.stableEnd D)) :
    (L.unitizationScalarMap D f g).snd=ScalarExtension.map f g.snd := rfl

/-- The scalar map preserves the same A-action on both unitizations. -/
theorem unitizationScalarMap_algebraMap (f : R →ₐ[A] S) (a : A) :
    L.unitizationScalarMap D f
      (algebraMap A (Unitization R (R ⊗[A] L.stableEnd D)) a)=
        algebraMap A (Unitization S (S ⊗[A] L.stableEnd D)) a := by
  apply Unitization.toProd_injective
  apply Prod.ext
  · change f (algebraMap A R a)=algebraMap A S a
    exact f.commutes a
  · change ScalarExtension.map f 0=0
    exact map_zero (ScalarExtension.map f)

/-- Entire unitization coordinates commute with every scalar map. -/
theorem unitizationBasis_natural (f : R →ₐ[A] S)
    (g : Unitization R (R ⊗[A] L.stableEnd D))
    (i : Unit ⊕ Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    f ((L.unitizationBasis D R).repr g i)=
      (L.unitizationBasis D S).repr (L.unitizationScalarMap D f g) i := by
  cases i with
  | inl i =>
      cases i
      rw [L.unitizationBasis_repr_fst D R,
        L.unitizationBasis_repr_fst D S,L.unitizationScalarMap_fst D f]
  | inr i =>
      rw [L.unitizationBasis_repr_snd D R,
        L.unitizationBasis_repr_snd D S,L.unitizationScalarMap_snd D f]
      exact L.stableTensorBasis_natural D R f g.snd i

/-- Every basis vector has the exact scalar-extended image. -/
theorem unitizationBasis_map (f : R →ₐ[A] S)
    (j : Unit ⊕ Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    L.unitizationScalarMap D f (L.unitizationBasis D R j)=
      L.unitizationBasis D S j := by
  apply (L.unitizationBasis D S).repr.injective
  ext i
  rw [←L.unitizationBasis_natural D f]
  by_cases h : j=i <;> simp [h]

/-- The regular matrix preserves every coefficient under the scalar map. -/
theorem unitizationRegularMatrix_natural (f : R →ₐ[A] S)
    (g : Unitization R (R ⊗[A] L.stableEnd D))
    (i j : Unit ⊕ Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    f (L.unitizationRegularMatrix D R g i j)=
      L.unitizationRegularMatrix D S (L.unitizationScalarMap D f g) i j := by
  simp only [unitizationRegularMatrix,LinearMap.toMatrix_apply]
  change f ((L.unitizationBasis D R).repr
    (g*(L.unitizationBasis D R j)) i)=
      (L.unitizationBasis D S).repr
        ((L.unitizationScalarMap D f g)*(L.unitizationBasis D S j)) i
  rw [L.unitizationBasis_natural D f,
    (L.unitizationScalarMap D f).map_mul,L.unitizationBasis_map D f]

/-- The same regular determinant is natural for every receiving A-algebra map. -/
theorem unitizationDeterminant_natural (f : R →ₐ[A] S)
    (g : Unitization R (R ⊗[A] L.stableEnd D)) :
    f (L.unitizationDeterminant D R g)=
      L.unitizationDeterminant D S (L.unitizationScalarMap D f g) := by
  change f ((L.unitizationRegularMatrix D R g).det)=
    (L.unitizationRegularMatrix D S (L.unitizationScalarMap D f g)).det
  rw [f.map_det]
  congr 1
  ext i j
  exact L.unitizationRegularMatrix_natural D f g i j
end LocalDensityMass.BasedLattice
