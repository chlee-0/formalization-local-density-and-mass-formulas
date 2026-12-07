import LocalDensityMass.Invariants.PrincipalMinorBinarySquare
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Basis

/-! The signed-square unit witness in Lemma 7.2. The binary orthogonal
decomposition supplies the submodules and their bases, which give the
changes of Gram matrix. -/

noncomputable section
namespace LocalDensityMass.PrincipalMinor

open _root_.Module

variable {R V : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup V] [Module R V]

/-- The signed determinant of an even perfect symmetric pairing is a unit square
modulo four in every finite basis. No binary basis is supplied by a caller. -/
theorem exists_unit_square_mod_four_of_even_perfect
    (h₂ : ¬ IsUnit (2 : R)) (B : _root_.LinearMap.BilinForm R V) [_root_.LinearMap.IsPerfPair B]
    (hB : B.IsSymm) (hself : ∀ x, (2 : R) ∣ B x x)
    {m : ℕ} (b : Basis (Fin m) R V) :
    ∃ u : Rˣ, (4 : R) ∣ (-1 : R)^(m/2) * (_root_.LinearMap.BilinForm.toMatrix b B).det - (u : R)^2 := by
  classical
  letI : Module.Free R V := Module.Free.of_basis b
  letI : Module.Finite R V := Module.Finite.of_basis b
  have hdiag (x : V) : ¬ IsUnit (B x x) := by
    intro hx
    obtain ⟨z, hz⟩ := hself x
    rw [hz] at hx
    exact h₂ (isUnit_of_mul_isUnit_left hx)
  obtain ⟨k, N, hN, horth, hperf⟩ :=
    hB.exists_binary_orthogonal_decomposition B hdiag
  let c : ∀ i : Fin k, Basis (Fin 2) R (N i) := fun i => Classical.choice (hperf i).1
  let e : (Σ _ : Fin k, Fin 2) ≃ Fin 2 × Fin k :=
    { toFun := fun x => (x.2, x.1)
      invFun := fun x => ⟨x.2, x.1⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by cases x; rfl }
  let d : Basis (Fin 2 × Fin k) R V := (hN.collectedBasis c).reindex e
  have hd (a : Fin 2) (i : Fin k) : d (a,i) = (c i a : V) := by
    simp [d, Basis.reindex_apply, e, DirectSum.IsInternal.collectedBasis_coe]
  have hcard : Fintype.card (Fin 2 × Fin k) = Fintype.card (Fin m) :=
    (Module.finrank_eq_card_basis d).symm.trans (Module.finrank_eq_card_basis b)
  have hmk : m = 2*k := by simpa using hcard.symm
  have hmdiv : m/2 = k := by omega
  let e₀ : (Fin 2 × Fin k) ≃ Fin m := Fintype.equivOfCardEq hcard
  let b₀ : Basis (Fin 2 × Fin k) R V := b.reindex e₀.symm
  let M := _root_.LinearMap.BilinForm.toMatrix b₀ B
  let P := b₀.toMatrix d
  let blocks : Fin k → Matrix (Fin 2) (Fin 2) R :=
    fun i => _root_.LinearMap.BilinForm.toMatrix (c i) (B.restrict (N i))
  have hblock : _root_.LinearMap.BilinForm.toMatrix d B = Matrix.blockDiagonal blocks := by
    ext ⟨a,i⟩ ⟨a',j⟩
    rw [_root_.LinearMap.BilinForm.toMatrix_apply, hd, hd]
    by_cases hij : i = j
    · subst j
      simp [blocks, Matrix.blockDiagonal_apply, _root_.LinearMap.BilinForm.toMatrix_apply]
    · rw [Matrix.blockDiagonal_apply_ne blocks a a' hij]
      exact horth i j hij _ (c i a).property _ (c j a').property
  have hcong : P.transpose * M * P = Matrix.blockDiagonal blocks := by
    dsimp [P, M]
    rw [_root_.LinearMap.BilinForm.toMatrix_mul_basis_toMatrix, hblock]
  have hM : IsUnit M.det := b₀.isUnit_det_of_isPerfPair b₀ B inferInstance
  have hP : IsUnit P.det := by
    have hPQ : P * d.toMatrix b₀ = 1 := Basis.toMatrix_mul_toMatrix_flip b₀ d
    exact IsUnit.of_mul_eq_one (d.toMatrix b₀).det (by
      rw [← Matrix.det_mul, hPQ, Matrix.det_one])
  have hsym (i : Fin k) : blocks i 1 0 = blocks i 0 1 := by
    simpa [blocks, _root_.LinearMap.BilinForm.toMatrix_apply] using
      hB.eq (c i 1 : V) (c i 0 : V)
  have hzero (i : Fin k) : (2 : R) ∣ blocks i 0 0 := by
    simpa [blocks, _root_.LinearMap.BilinForm.toMatrix_apply] using hself (c i 0 : V)
  have hone (i : Fin k) : (2 : R) ∣ blocks i 1 1 := by
    simpa [blocks, _root_.LinearMap.BilinForm.toMatrix_apply] using hself (c i 1 : V)
  obtain ⟨u, hu⟩ := exists_unit_square_mod_four_of_binary_congruence
    h₂ M P hM hP blocks hcong hsym hzero hone
  have hmat : M = (_root_.LinearMap.BilinForm.toMatrix b B).reindex e₀.symm e₀.symm := by
    ext i j
    simp [M, b₀, _root_.LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply, Matrix.reindex_apply]
  have hdet : M.det = (_root_.LinearMap.BilinForm.toMatrix b B).det := by
    rw [hmat, Matrix.det_reindex_self]
  exact ⟨u, by simpa only [Fintype.card_fin, hmdiv, hdet] using hu⟩

/-- For a symmetric pairing, even basis diagonals give even self-pairings on
all vectors. The cross term is the literal2 B(v,w). -/
theorem two_dvd_apply_self_of_even_basis (B : _root_.LinearMap.BilinForm R V) (hB : B.IsSymm)
    {m : ℕ} (b : Basis (Fin m) R V) (hdiag : ∀ i, (2 : R) ∣ B (b i) (b i))
    (x : V) : (2 : R) ∣ B x x := by
  classical
  have hsmul (a : R) (v : V) (hv : (2 : R) ∣ B v v) :
      (2 : R) ∣ B (a • v) (a • v) := by
    obtain ⟨z, hz⟩ := hv
    refine ⟨a*a*z, ?_⟩
    simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul]
    rw [hz]
    ring
  have hadd (v w : V) (hv : (2 : R) ∣ B v v) (hw : (2 : R) ∣ B w w) :
      (2 : R) ∣ B (v+w) (v+w) := by
    have heq : B (v+w) (v+w) = B v v + B w w + 2*B v w := by
      simp only [map_add, _root_.LinearMap.add_apply]
      rw [hB.eq w v]
      ring
    rw [heq]
    exact dvd_add (dvd_add hv hw) ⟨B v w, rfl⟩
  have hsum (s : Finset (Fin m)) :
      (2 : R) ∣ B (∑ i ∈ s, b.repr x i • b i) (∑ i ∈ s, b.repr x i • b i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact hadd _ _ (hsmul _ _ (hdiag a)) ih
  simpa only [b.sum_repr] using hsum Finset.univ

/-- The witness from even diagonals in the basis. -/
theorem exists_unit_square_mod_four_of_even_basis
    (h₂ : ¬ IsUnit (2 : R)) (B : _root_.LinearMap.BilinForm R V) [_root_.LinearMap.IsPerfPair B] (hB : B.IsSymm)
    {m : ℕ} (b : Basis (Fin m) R V) (hdiag : ∀ i, (2 : R) ∣ B (b i) (b i)) :
    ∃ u : Rˣ, (4 : R) ∣ (-1 : R)^(m/2) * (_root_.LinearMap.BilinForm.toMatrix b B).det - (u : R)^2 :=
  exists_unit_square_mod_four_of_even_perfect h₂ B hB
    (two_dvd_apply_self_of_even_basis B hB b hdiag) b

/-- The signed-square unit witness on the even unimodular Gram.
This includes size zero and uses neither a supplied decomposition nor a square certificate. -/
theorem exists_unit_square_mod_four_of_even_matrix
    (h₂ : ¬ IsUnit (2 : R)) {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (hM : M.IsSymm) (hdet : IsUnit M.det) (hdiag : ∀ i, (2 : R) ∣ M i i) :
    ∃ u : Rˣ, (4 : R) ∣ (-1 : R)^(m/2) * M.det - (u : R)^2 := by
  classical
  let b := Pi.basisFun R (Fin m)
  let B : _root_.LinearMap.BilinForm R (Fin m → R) := Matrix.toBilin b M
  have hB : B.IsSymm := (Matrix.isSymm_toBilin_iff_isSymm b).mpr hM
  letI : _root_.LinearMap.IsPerfPair B := b.isPerfPair_of_isUnit_det b B (by
    change IsUnit (_root_.LinearMap.BilinForm.toMatrix b B).det
    simpa [B] using hdet)
  have hb (i : Fin m) : (2 : R) ∣ B (b i) (b i) := by
    have h := hdiag i
    simpa only [B, ← _root_.LinearMap.BilinForm.toMatrix_apply, _root_.LinearMap.BilinForm.toMatrix_toBilin] using h
  simpa only [B, _root_.LinearMap.BilinForm.toMatrix_toBilin] using
    exists_unit_square_mod_four_of_even_basis h₂ B hB b hb

end LocalDensityMass.PrincipalMinor
