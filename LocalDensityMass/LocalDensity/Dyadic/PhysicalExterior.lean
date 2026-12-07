import LocalDensityMass.Lattice.ExteriorFiltration
import LocalDensityMass.Geometry.WallForm.WallForm

/-! Physical exterior square with the same exterior
ambient and Gram. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
section AlternatingMatrix
variable {F : Type*} [Field F] {n : ℕ}
private def originalSkewPair : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F]
    Matrix (Fin n) (Fin n) F :=
  vecMulVecBilin F F - (vecMulVecBilin F F).flip

private theorem originalSkewPair_self (v : Fin n → F) : originalSkewPair v v = 0 := by
  change Matrix.vecMulVec v v - Matrix.vecMulVec v v = 0
  exact sub_self _

private def originalSkewAlternating :
    (Fin n → F) [⋀^Fin 2]→ₗ[F] Matrix (Fin n) (Fin n) F := by
  refine { toFun := fun v => originalSkewPair (v 0) (v 1)
           map_update_add' := ?_
           map_update_smul' := ?_
           map_eq_zero_of_eq' := ?_ }
  · let decEqFin : DecidableEq (Fin 2) := inferInstance
    intro hDec v j x y
    have hdec : hDec = decEqFin := Subsingleton.elim _ _
    subst hDec
    have hj : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl <;>
      simp only [Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
        map_add, LinearMap.add_apply]
  · let decEqFin : DecidableEq (Fin 2) := inferInstance
    intro hDec v j a x
    have hdec : hDec = decEqFin := Subsingleton.elim _ _
    subst hDec
    have hj : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl <;>
      simp only [Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
        map_smul, LinearMap.smul_apply, RingHom.id_apply]
  · intro v j k h hjk
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact (congrArg (fun t => originalSkewPair t (v 1)) h).trans
        (originalSkewPair_self (v 1))
    · exact (congrArg (fun t => originalSkewPair (v 0) t) h).trans
        (originalSkewPair_self (v 0))
    · exact (hjk rfl).elim
end AlternatingMatrix

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Source rho on the same base-field exterior space. -/
def exteriorLieMap : (⋀[F]^2 (Fin n → F)) →ₗ[F] Matrix (Fin n) (Fin n) F :=
  { toFun := fun w => exteriorPower.alternatingMapLinearEquiv originalSkewAlternating w *
      L.gram.map (algebraMap A F)
    map_add' := by intro x y; rw [map_add, Matrix.add_mul]
    map_smul' := by intro a x; rw [map_smul, Matrix.smul_mul]; rfl }

/-- The normalization v wedge w |-> (vwt-wvt)H. -/
theorem exteriorLieMap_wedge (v w : Fin n → F) :
    L.exteriorLieMap (exteriorPower.ιMulti F 2 ![v,w]) =
      (Matrix.vecMulVec v w - Matrix.vecMulVec w v) * L.gram.map (algebraMap A F) := by
  change exteriorPower.alternatingMapLinearEquiv originalSkewAlternating
    (exteriorPower.ιMulti F 2 ![v,w]) * _ = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

section IntegralLattice
variable {κ : Type*} [IsDiscreteValuationRing A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- The whole source J_L in the same base-field exterior space. The finite
Jordan cutoff is separate. This definition does not assert stabilization. -/
def integralExteriorLattice : Submodule A (⋀[F]^2 (Fin n → F)) :=
  ⨆ i : ℕ, L.latticeWedge D i

/-- Source rho(J_L), with the F-map restricted along A scalars. -/
def integralExteriorLieImage : Submodule A (Matrix (Fin n) (Fin n) F) :=
  (L.integralExteriorLattice D).map (L.exteriorLieMap.restrictScalars A)

/-- Every source denominator/wedge generator retains the same normalization. -/
theorem exteriorLieMap_scaled_wedge (i : ℕ)
    (v w : L.normLattice D.uniformizer i) :
    L.exteriorLieMap (((algebraMap A F D.uniformizer)⁻¹^i) •
      exteriorPower.ιMulti F 2 ![fun j => algebraMap A F (v.val j),
        fun j => algebraMap A F (w.val j)]) =
      ((algebraMap A F D.uniformizer)⁻¹^i) •
        ((Matrix.vecMulVec (fun j => algebraMap A F (v.val j))
            (fun j => algebraMap A F (w.val j)) -
          Matrix.vecMulVec (fun j => algebraMap A F (w.val j))
            (fun j => algebraMap A F (v.val j))) * L.gram.map (algebraMap A F)) := by
  rw [map_smul, L.exteriorLieMap_wedge]

/-- Every generator lies in the whole J_L. -/
theorem scaledWedge_mem_integralExteriorLattice (i : ℕ)
    (v w : L.normLattice D.uniformizer i) :
    (((algebraMap A F D.uniformizer)⁻¹^i) •
      exteriorPower.ιMulti F 2 ![fun j => algebraMap A F (v.val j),
        fun j => algebraMap A F (w.val j)]) ∈ L.integralExteriorLattice D := by
  have hi : L.latticeWedge D i ≤ L.integralExteriorLattice D := le_iSup _ i
  exact hi (Submodule.subset_span ⟨(v,w),rfl⟩)

/-- The normalized skew outer product lies in the rho(J_L).
This statement does not assert that it is an integral tangent. -/
theorem scaledWedge_matrix_mem_integralExteriorLieImage (i : ℕ)
    (v w : L.normLattice D.uniformizer i) :
    ((algebraMap A F D.uniformizer)⁻¹^i) •
      ((Matrix.vecMulVec (fun j => algebraMap A F (v.val j))
          (fun j => algebraMap A F (w.val j)) -
        Matrix.vecMulVec (fun j => algebraMap A F (w.val j))
          (fun j => algebraMap A F (v.val j))) * L.gram.map (algebraMap A F)) ∈
      L.integralExteriorLieImage D := by
  rw [← L.exteriorLieMap_scaled_wedge D i v w]
  exact Submodule.mem_map.mpr
    ⟨_,L.scaledWedge_mem_integralExteriorLattice D i v w,rfl⟩

-- The Lie range is identityDualMatrix. The exact A/field/
-- FracR tensor comparisons and both Lie inclusions remain open. No caller model.
end IntegralLattice
end LocalDensityMass.BasedLattice
