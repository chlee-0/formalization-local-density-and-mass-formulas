import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflection

/-! Q integral orthogonal group and canonical residue actions.
These are groups of points, not smooth models or special-fiber maps. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Q-preserving linear automorphisms, including degenerate polar forms. -/
def orthogonalGroup (Q : QuadraticForm R V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {e | ∀ x, Q (e x) = Q x}
  one_mem' x := rfl
  mul_mem' {e f} he hf x := by
    change Q (e (f x)) = Q x
    rw [he,hf]
  inv_mem' {e} he x := by
    have h := he (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.symm

/-- An orthogonal group element is a library Q-isometry. -/
def orthogonalIsometry {Q : QuadraticForm R V} (e : orthogonalGroup Q) :
    Q.IsometryEquiv Q where
  toLinearEquiv := e.val
  map_app' := e.property

end LocalDensityMass.Quadratic
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

abbrev integralOrthogonalGroup := Quadratic.orthogonalGroup L.Q

abbrev residualOrthogonalGroup (i : ℕ) :=
  letI := L.residualModule D i;
  @Quadratic.orthogonalGroup κ (L.Residual D i) _ _ (L.residualModule D i)
    (L.residualQuadratic D i)

instance residualOrthogonalGroup_finite (i : ℕ) : Finite (L.residualOrthogonalGroup D i) := by
  letI := L.residualModule D i
  apply Finite.of_injective
    (fun e : L.residualOrthogonalGroup D i => (e.val : L.Residual D i → L.Residual D i))
  intro e f h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  exact congrFun h z

/-- Reduction of integral Q-automorphisms on each canonical V_i. -/
def residualOrthogonalHom (i : ℕ) :
    L.integralOrthogonalGroup →* L.residualOrthogonalGroup D i where
  toFun e := ⟨IntegralIsometry.residualEquiv (L := L) (M := L) (Quadratic.orthogonalIsometry e) D i,
    IntegralIsometry.residualEquiv_quadratic (L := L) (M := L) (Quadratic.orthogonalIsometry e) D i⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
    rfl
  map_mul' e f := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
    rfl

/-- Simultaneous kernel of the residue actions, with all natural levels. -/
def residualActionKernel : Subgroup L.integralOrthogonalGroup :=
  ⨅ i : ℕ, (L.residualOrthogonalHom D i).ker

/-- The checked integral reflection as an element of O(L,Q). -/
def integralReflectionElement (i : ℕ) (v : L.normLattice D.uniformizer i)
    (hv : IsUnit (L.integralQValue D.uniformizer i v)) : L.integralOrthogonalGroup :=
  ⟨(L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).toLinearEquiv,
    (L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).map_app⟩

/-- The source odd reflection lies in the simultaneous residue-action kernel. -/
theorem integralReflectionElement_mem_kernel (i : ℕ)
    (v : L.normLattice D.uniformizer i) (hv : IsUnit (L.integralQValue D.uniformizer i v))
    (hp : ∀ y : L.normLattice D.uniformizer i, D.uniformizer^(i+1) ∣ L.h v y) :
    L.integralReflectionElement D i v hv ∈ L.residualActionKernel D := by
  simp only [residualActionKernel,Subgroup.mem_iInf,MonoidHom.mem_ker]
  intro j
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  change ((L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).residualEquiv D j) z = z
  exact L.integralReflection_residual_trivial (D := D) i v hv hp j z

/-- Every odd index supplies a reflection in this kernel. No component
class or special-fiber lift is inferred from group-of-points reduction alone. -/
theorem exists_oddReflectionElement (i : ℕ) (hi : i ∈ L.oddResidualIndices D) :
    ∃ v : L.normLattice D.uniformizer i,
      ∃ hv : IsUnit (L.integralQValue D.uniformizer i v),
        L.integralReflectionElement D i v hv ∈ L.residualActionKernel D := by
  obtain ⟨v,hv,hp,_⟩ := L.exists_oddIndexIntegralReflection (D := D) i hi
  exact ⟨v,hv,L.integralReflectionElement_mem_kernel D i v hv hp⟩

end LocalDensityMass.BasedLattice
