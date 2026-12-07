import LocalDensityMass.Lattice.UnramifiedLatticeBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflectionPointBasic

/-! The receiving integral reflection is the same tensor reflection.
All norm vectors, normalized coefficients, both matrices and coordinates
are retained under the unramified lattice equivalence. -/
noncomputable section
open Module TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
variable [IsDomain O] [CharZero O]

/-- The same old tensor vector and receiving norm unit form a reflection-open point. No scalar reflection identification is supplied. -/
def localEtaleReflectionPoint (i : ℕ)
    (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
    (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v)) :
    L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero O where
  vector := (L.localEtaleNormEquiv D i).symm v
  normUnit := hv.unit
  norm_eq := by
    rw [hv.unit_spec, ← L.localEtaleNormEquiv_normalized]
    rw [LinearEquiv.apply_symm_apply]

omit [IsDomain O] [CharZero O] in
/-- The complete tensor norm vector recovers the receiving vector. -/
theorem localEtaleReflectionPoint_vector (i : ℕ)
    (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
    (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v)) :
    L.scalarCoordinates (L.tensorNormInclusion D.uniformizer i
      (L.localEtaleReflectionPoint D i v hv).vector) = v.val := by
  rw [← L.localEtaleNormEquiv_coordinates]
  exact congrArg Subtype.val ((L.localEtaleNormEquiv D i).apply_symm_apply v)

omit [IsDiscreteValuationRing A] [CharZero A] [IsLocalRing O] [Module.Finite A O]
  [Algebra.Etale A O] [IsDomain O] [CharZero O] in
/-- The tensor basis has standard receiving coordinates. -/
theorem scalarCoordinates_tensorBasis (j : Fin n) :
    L.scalarCoordinates (L.tensorBasis (T := O) j) = Pi.single j 1 := by
  ext k
  simp [tensorBasis, Basis.baseChange_apply, scalarCoordinates_tmul,
    Pi.basisFun_apply, Pi.single_apply]

omit [IsDiscreteValuationRing A] [CharZero A] [IsLocalRing O] [Module.Finite A O]
  [Algebra.Etale A O] [IsDomain O] [CharZero O] in
/-- The whole receiving coordinate map agrees with the same old tensor basis. -/
theorem scalarCoordinates_tensorBasis_equivFun (x : O ⊗[A] (Fin n → A)) :
    L.scalarCoordinates x = (L.tensorBasis (T := O)).equivFun x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s v =>
    ext k
    simp [scalarCoordinates_tmul, tensorBasis, Basis.equivFun_apply,
      Basis.baseChange_repr_tmul, Pi.basisFun_repr, Algebra.smul_def, mul_comm]

omit [CharZero O] in
/-- The old tensor coefficient is the receiving reflection coefficient;
π division and unit cancellation occur only in the domain O. -/
theorem localEtaleReflectionPoint_coefficient (i : ℕ)
    (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
    (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v)) (x : O ⊗[A] (Fin n → A)) :
    L.tensorReflectionCoefficient D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.localEtaleReflectionPoint D i v hv) x =
    (L.localEtaleLattice (O := O)).reflectionCoefficient (algebraMap A O D.uniformizer) i
      (fun h => D.uniformizer_irreducible.ne_zero
        (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv
      (L.scalarCoordinates x) := by
  have hp : algebraMap A O D.uniformizer ≠ 0 := fun h =>
    D.uniformizer_irreducible.ne_zero (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hp) hv.ne_zero)
  have hu : ((L.localEtaleReflectionPoint D i v hv).normUnit : O) =
      (L.localEtaleLattice (O := O)).integralQValue (algebraMap A O D.uniformizer) i v := hv.unit_spec
  rw [← map_pow, ← hu, L.tensorReflectionCoefficient_spec]
  rw [hu, map_pow, (L.localEtaleLattice (O := O)).reflectionCoefficient_spec]
  calc
    _ = (L.localEtaleLattice (O := O)).h (L.scalarCoordinates x)
        (L.scalarCoordinates (L.tensorNormInclusion D.uniformizer i
          (L.localEtaleReflectionPoint D i v hv).vector)) :=
      (L.scalarCoordinates_pairing (E := FractionRing O) LocalEtaleLattice.scalarInjective _ _).symm
    _ = (L.localEtaleLattice (O := O)).h (L.scalarCoordinates x) v := by
      rw [L.localEtaleReflectionPoint_vector D i v hv]
    _ = _ := (L.localEtaleLattice (O := O)).h_symmetric.eq _ _

omit [CharZero O] in
/-- Entire reflection endomorphisms commute with scalar coordinates. -/
theorem localEtaleReflectionPoint_linear (i : ℕ)
    (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
    (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v)) (x : O ⊗[A] (Fin n → A)) :
    L.scalarCoordinates (L.tensorReflectionLinear D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.localEtaleReflectionPoint D i v hv) x) =
    (L.localEtaleLattice (O := O)).reflectionLinear (algebraMap A O D.uniformizer) i
      (fun h => D.uniformizer_irreducible.ne_zero
        (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv (L.scalarCoordinates x) := by
  rw [tensorReflectionLinear_apply, map_sub, map_smul, localEtaleReflectionPoint_vector,
    localEtaleReflectionPoint_coefficient, reflectionLinear_apply]

/-- Both matrices of the receiving reflection are the same old reflection point, with the full Gram equation. -/
theorem localEtaleReflectionPoint_matrix (i : ℕ)
    (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
    (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v)) :
    (L.localEtalePointEquiv (O := O)).symm
      ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
        (algebraMap A O D.uniformizer) i
        (fun h => D.uniformizer_irreducible.ne_zero
          (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv) =
      L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v hv) := by
  apply NaiveOrthogonal.Point.matrix_injective L.gram
  ext j k
  change ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
    (algebraMap A O D.uniformizer) i _ v hv).matrix j k = _
  have hp : algebraMap A O D.uniformizer ≠ 0 := fun h =>
    D.uniformizer_irreducible.ne_zero (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))
  have hn := congrArg (fun x : Fin n → O => x j)
    ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint_apply
      (algebraMap A O D.uniformizer) i hp v hv (Pi.single k 1))
  have he := L.localEtaleReflectionPoint_linear D i v hv (L.tensorBasis (T := O) k)
  rw [L.scalarCoordinates_tensorBasis] at he
  have he' := congrArg (fun x : Fin n → O => x j) he
  rw [L.scalarCoordinates_tensorBasis_equivFun] at he'
  change (L.tensorBasis (T := O)).equivFun
    (L.tensorReflection D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.localEtaleReflectionPoint D i v hv) (L.tensorBasis (T := O) k)) j = _ at he'
  change _ = LinearMap.toMatrix (L.tensorBasis (T := O)) (L.tensorBasis (T := O))
    (L.tensorReflection D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.localEtaleReflectionPoint D i v hv)).toLinearMap j k
  rw [LinearMap.toMatrix_apply, ← Basis.equivFun_apply]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hn.trans he'.symm
end LocalDensityMass.BasedLattice
