import LocalDensityMass.Geometry.Residual.ResidualLattice
import LocalDensityMass.Lattice.JordanRanks
import LocalDensityMass.Lattice.OrthogonalSums
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Algebra.Algebra.RestrictScalars

/-! The objects, map and surjectivity in the first paragraph of
`lem:N-exterior-filtration`. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "φ" => algebraMap A F
local notation "V" => (Fin n → F)
local notation "W" => (⋀[F]^2 V)

local instance (priority := high) exteriorAmbientAddCommGroup : AddCommGroup W :=
  { (inferInstance : AddCommMonoid W) with
    neg := fun x => (-1 : F) • x
    sub := fun a b => a + (-1 : F) • b
    sub_eq_add_neg := fun _ _ => rfl
    zsmul := fun n x => (n : F) • x
    zsmul_zero' := fun x => by
      show ((0 : ℤ) : F) • x = 0
      rw [Int.cast_zero, zero_smul]
    zsmul_succ' := fun n x => by
      show ((n.succ : ℤ) : F) • x = ((n : ℤ) : F) • x + x
      push_cast
      rw [add_smul, one_smul]
    zsmul_neg' := fun n x => by
      show ((Int.negSucc n : ℤ) : F) • x =
        (-1 : F) • (((n.succ : ℤ) : F) • x)
      push_cast
      rw [smul_smul, neg_one_mul]
    neg_add_cancel := fun x => by
      show (-1 : F) • x + x = 0
      calc
        (-1 : F) • x + x = (-1 : F) • x + (1 : F) • x := by rw [one_smul]
        _ = ((-1 : F) + 1) • x := (add_smul (-1 : F) 1 x).symm
        _ = 0 := by rw [neg_add_cancel, zero_smul] }

/-- Multiplication by the uniformizer raises the norm level. -/
theorem normLattice_pi_smul_mem (i : ℕ) {x : Fin n → A}
    (hx : x ∈ L.normLattice π i) : π • x ∈ L.normLattice π (i+1) := by
  refine ⟨L.pairingLattice_pi_predecessor π (i+1) (by simpa using hx.1), ?_⟩
  rw [QuadraticMap.map_smul]
  change 2 * π ^ (i+1) ∣ (π * π) * L.Q x
  obtain ⟨a, ha⟩ := hx.2
  rw [ha]
  refine ⟨π * a, ?_⟩
  rw [pow_succ]
  ring

/-- The norm lattices form a decreasing filtration. -/
theorem normLattice_antitone {i j : ℕ} (hij : i ≤ j) :
    L.normLattice π j ≤ L.normLattice π i := by
  intro x hx
  exact ⟨L.pairingLattice_antitone π hij hx.1,
    (mul_dvd_mul_left 2 (pow_dvd_pow π hij)).trans hx.2⟩

/-- The literal denominator πB_i, inside B_(i+1). -/
def normLatticeStep (i : ℕ) : Submodule A (L.normLattice π (i+1)) :=
  (L.scalarLattice (L.normLattice π i) π).comap (L.normLattice π (i+1)).subtype

theorem mem_normLatticeStep (i : ℕ) (x : L.normLattice π (i+1)) :
    x ∈ L.normLatticeStep D i ↔
      ∃ y ∈ L.normLattice π i, π • y = (x : Fin n → A) :=
  L.mem_scalarLattice (L.normLattice π i) π x

theorem pi_smul_mem_normLatticeStep (i : ℕ) (x : L.normLattice π (i+1)) :
    π • x ∈ L.normLatticeStep D i := by
  apply (L.mem_normLatticeStep D i (π • x)).mpr
  exact ⟨x, L.normLattice_antitone D (by omega) x.property, rfl⟩

abbrev NormStepQuotient (i : ℕ) :=
  (L.normLattice π (i+1)) ⧸ L.normLatticeStep D i

def normStepModule (i : ℕ) : Module κ (L.NormStepQuotient D i) :=
  ResidueScalars.module D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i))

private def integralVector : (Fin n → A) →ₗ[A] V where
  toFun x := fun k => φ (x k)
  map_add' x y := by ext k; simp
  map_smul' a x := by ext k; simp [Algebra.smul_def]

private theorem integralVector_smul (a : A) (x : Fin n → A) :
    integralVector (F := F) (a • x) = φ a • integralVector (F := F) x := by
  ext k
  simp [integralVector, Algebra.smul_def]

/-- π^(-j) ∧²_A B_j in the base-field exterior space. -/
def latticeWedge (j : ℕ) : Submodule A W :=
  Submodule.span A (Set.range fun p : L.normLattice π j × L.normLattice π j =>
    ((φ π)⁻¹ ^ j) • exteriorPower.ιMulti F 2
      ![integralVector (F := F) (p.1 : Fin n → A),
        integralVector (F := F) (p.2 : Fin n → A)])

/-- The source J_(≤i), with its finite range and norm lattices. -/
def exteriorFiltration (i : ℕ) : Submodule A W :=
  ⨆ j ∈ Finset.range (i+1), L.latticeWedge D j

theorem latticeWedge_le_exteriorFiltration {j i : ℕ} (hji : j ≤ i) :
    L.latticeWedge D j ≤ L.exteriorFiltration D i :=
  le_iSup_of_le j (le_iSup_of_le (Finset.mem_range.mpr (by omega)) le_rfl)

theorem exteriorFiltration_mono {i i' : ℕ} (h : i ≤ i') :
    L.exteriorFiltration D i ≤ L.exteriorFiltration D i' := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  exact L.latticeWedge_le_exteriorFiltration D (by
    have := Finset.mem_range.mp hj
    omega)

private theorem uniformizer_field_ne_zero : φ π ≠ 0 := by
  intro h
  exact D.uniformizer_irreducible.ne_zero
    ((IsFractionRing.injective A F) (by simpa using h))

private theorem cancel_wedge_scale (i : ℕ) :
    φ π * (φ π)⁻¹ ^ (i+1) = (φ π)⁻¹ ^ i := by
  rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (uniformizer_field_ne_zero D)]
  simp

/-- The next filtration quotient is killed by π. -/
theorem pi_smul_mem_exteriorFiltration (i : ℕ)
    (x : L.exteriorFiltration D (i+1)) :
    π • (x : W) ∈ L.exteriorFiltration D i := by
  have hle : L.exteriorFiltration D (i+1) ≤
      (L.exteriorFiltration D i).comap (π • (LinearMap.id : W →ₗ[A] W)) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v, w⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap,
      LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hji : j ≤ i
    · exact (L.exteriorFiltration D i).smul_mem π
        (L.latticeWedge_le_exteriorFiltration D hji
          (Submodule.subset_span ⟨(v, w), rfl⟩))
    · have hj' : j = i+1 := by
        have := Finset.mem_range.mp hj
        omega
      subst j
      rw [← algebraMap_smul F π, smul_smul, cancel_wedge_scale D i]
      exact L.latticeWedge_le_exteriorFiltration D le_rfl
        (Submodule.subset_span
          ⟨(⟨v, L.normLattice_antitone D (by omega) v.property⟩,
            ⟨w, L.normLattice_antitone D (by omega) w.property⟩), rfl⟩)
  exact hle x.property

def exteriorFiltrationStep (i : ℕ) :
    Submodule A (L.exteriorFiltration D (i+1)) :=
  (L.exteriorFiltration D i).comap (L.exteriorFiltration D (i+1)).subtype

abbrev ExteriorStepQuotient (i : ℕ) :=
  (L.exteriorFiltration D (i+1)) ⧸ (L.exteriorFiltrationStep D i)

def exteriorStepModule (i : ℕ) : Module κ (L.ExteriorStepQuotient D i) :=
  ResidueScalars.module D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.exteriorFiltrationStep D i)
      (fun x => Submodule.mem_comap.mpr (L.pi_smul_mem_exteriorFiltration D i x)))

private def fieldWedge : V →ₗ[F] V →ₗ[F] W :=
  LinearMap.mk₂ F (fun v w => exteriorPower.ιMulti F 2 ![v, w])
    (fun v v' w => (exteriorPower.ιMulti F 2).map_vecCons_add ![w] v v')
    (fun a v w => (exteriorPower.ιMulti F 2).map_vecCons_smul ![w] a v)
    (fun v w w' => by
      simpa using ((exteriorPower.ιMulti F 2).curryLeft v).map_vecCons_add ![] w w')
    (fun a v w => by
      simpa using ((exteriorPower.ιMulti F 2).curryLeft v).map_vecCons_smul ![] a w)

private def liftedWedge (i : ℕ) :
    (L.normLattice π (i+1)) →ₗ[A]
      (L.normLattice π (i+1)) →ₗ[A] L.exteriorFiltration D (i+1) := by
  refine LinearMap.mk₂ A (fun v w =>
    ⟨((φ π)⁻¹ ^ (i+1)) • fieldWedge
      (integralVector (F := F) (v : Fin n → A))
      (integralVector (F := F) (w : Fin n → A)),
      L.latticeWedge_le_exteriorFiltration D le_rfl
        (Submodule.subset_span ⟨(v, w), rfl⟩)⟩) ?_ ?_ ?_ ?_
  · intro v v' w
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, smul_add]
  · intro a v w
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [integralVector_smul, map_smul, LinearMap.smul_apply]
    rw [← algebraMap_smul F a (((φ π)⁻¹ ^ (i+1)) • fieldWedge
      (integralVector (F := F) (v : Fin n → A))
      (integralVector (F := F) (w : Fin n → A)) : W)]
    exact smul_comm _ _ _
  · intro v w w'
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, smul_add]
  · intro a v w
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [integralVector_smul, map_smul]
    rw [← algebraMap_smul F a (((φ π)⁻¹ ^ (i+1)) • fieldWedge
      (integralVector (F := F) (v : Fin n → A))
      (integralVector (F := F) (w : Fin n → A)) : W)]
    exact smul_comm _ _ _

private def quotientWedge (i : ℕ) :
    (L.normLattice π (i+1)) →ₗ[A]
      (L.normLattice π (i+1)) →ₗ[A] L.ExteriorStepQuotient D i :=
  LinearMap.mk₂ A
    (fun v w => (L.exteriorFiltrationStep D i).mkQ (L.liftedWedge D i v w))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

private theorem quotientWedge_left_zero (i : ℕ)
    {v : L.normLattice π (i+1)} (hv : v ∈ L.normLatticeStep D i)
    (w : L.normLattice π (i+1)) : L.quotientWedge D i v w = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (L.exteriorFiltrationStep D i)).mpr
  obtain ⟨y, hy, he⟩ := (L.mem_normLatticeStep D i v).mp hv
  change ((φ π)⁻¹ ^ (i+1)) •
    fieldWedge (integralVector (F := F) v.val) (integralVector (F := F) w.val) ∈
      L.exteriorFiltration D i
  rw [← he, integralVector_smul, map_smul, LinearMap.smul_apply, smul_smul,
    mul_comm ((φ π)⁻¹ ^ (i+1)), cancel_wedge_scale D i]
  exact L.latticeWedge_le_exteriorFiltration D le_rfl
    (Submodule.subset_span
      ⟨(⟨y, hy⟩, ⟨w, L.normLattice_antitone D (by omega) w.property⟩), rfl⟩)

private theorem quotientWedge_right_zero (i : ℕ)
    (v : L.normLattice π (i+1))
    {w : L.normLattice π (i+1)} (hw : w ∈ L.normLatticeStep D i) :
    L.quotientWedge D i v w = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (L.exteriorFiltrationStep D i)).mpr
  obtain ⟨y, hy, he⟩ := (L.mem_normLatticeStep D i w).mp hw
  change ((φ π)⁻¹ ^ (i+1)) •
    fieldWedge (integralVector (F := F) v.val) (integralVector (F := F) w.val) ∈
      L.exteriorFiltration D i
  rw [← he, integralVector_smul, map_smul, smul_smul,
    mul_comm ((φ π)⁻¹ ^ (i+1)), cancel_wedge_scale D i]
  exact L.latticeWedge_le_exteriorFiltration D le_rfl
    (Submodule.subset_span
      ⟨(⟨v, L.normLattice_antitone D (by omega) v.property⟩, ⟨y, hy⟩), rfl⟩)

private def descendedWedge (i : ℕ) :
    L.NormStepQuotient D i →ₗ[A]
      L.NormStepQuotient D i →ₗ[A] L.ExteriorStepQuotient D i :=
  (L.quotientWedge D i).liftQ₂ (L.normLatticeStep D i) (L.normLatticeStep D i)
    (by intro v hv; ext w; exact L.quotientWedge_left_zero D i hv w)
    (by intro w hw; ext v; exact L.quotientWedge_right_zero D i v hw)

private theorem normStep_scalar (i : ℕ) (a : A) (x : L.NormStepQuotient D i) :
    letI := L.normStepModule D i; (D.reduction a) • x = a • x :=
  ResidueScalars.module_map_smul D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i)) a x

private theorem exteriorStep_scalar (i : ℕ) (a : A) (x : L.ExteriorStepQuotient D i) :
    letI := L.exteriorStepModule D i; (D.reduction a) • x = a • x :=
  ResidueScalars.module_map_smul D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.exteriorFiltrationStep D i) (L.pi_smul_mem_exteriorFiltration D i)) a x

private def residueWedge (i : ℕ) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    L.NormStepQuotient D i →ₗ[κ]
      L.NormStepQuotient D i →ₗ[κ] L.ExteriorStepQuotient D i := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  refine LinearMap.mk₂ κ (fun x y => L.descendedWedge D i x y) ?_ ?_ ?_ ?_
  · intro x y z; exact congrArg (fun f => f z) (map_add (L.descendedWedge D i) x y)
  · intro a x y
    obtain ⟨b, rfl⟩ := D.reduction_surjective a
    rw [L.normStep_scalar D i, map_smul, LinearMap.smul_apply, L.exteriorStep_scalar D i]
  · intro x y z; exact map_add (L.descendedWedge D i x) y z
  · intro a x y
    obtain ⟨b, rfl⟩ := D.reduction_surjective a
    rw [L.normStep_scalar D i, map_smul, L.exteriorStep_scalar D i]

private theorem residueWedge_self (i : ℕ) (x : L.NormStepQuotient D i) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    L.residueWedge D i x x = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (L.normLatticeStep D i) x
  change (Submodule.Quotient.mk (p := L.exteriorFiltrationStep D i)
    (L.liftedWedge D i v v) : L.ExteriorStepQuotient D i) = 0
  have h : L.liftedWedge D i v v = 0 := by
    apply Subtype.ext
    change ((φ π)⁻¹ ^ (i+1)) • exteriorPower.ιMulti F 2
      ![integralVector (F := F) v.val, integralVector (F := F) v.val] = 0
    rw [(exteriorPower.ιMulti F 2).map_eq_zero_of_eq _
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide), smul_zero]
  exact congrArg (fun u =>
    (Submodule.Quotient.mk u : L.ExteriorStepQuotient D i)) h

private def residueAlternatingWedge (i : ℕ) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    (L.NormStepQuotient D i) [⋀^Fin 2]→ₗ[κ] L.ExteriorStepQuotient D i := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  refine { toFun := fun v => L.residueWedge D i (v 0) (v 1)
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
    · exact (congrArg (fun t => L.residueWedge D i t (v 1)) h).trans
        (L.residueWedge_self D i (v 1))
    · exact (congrArg (fun t => L.residueWedge D i (v 0) t) h).trans
        (L.residueWedge_self D i (v 0))
    · exact (hjk rfl).elim

/-- The map, descended from the scaled wedges on representatives. -/
def exteriorStepMap (i : ℕ) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    (⋀[κ]^2 (L.NormStepQuotient D i)) →ₗ[κ] L.ExteriorStepQuotient D i := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  exact exteriorPower.alternatingMapLinearEquiv (L.residueAlternatingWedge D i)

private theorem scaledWedge_mem (i : ℕ) (v w : L.normLattice π (i+1)) :
    ((φ π)⁻¹ ^ (i+1)) • exteriorPower.ιMulti F 2
      ![integralVector (F := F) (v : Fin n → A), integralVector (F := F) (w : Fin n → A)] ∈
        L.exteriorFiltration D (i+1) :=
  L.latticeWedge_le_exteriorFiltration D le_rfl
    (Submodule.subset_span ⟨(v, w), rfl⟩)

/-- The literal generator formula in eq:N-exterior-quotient. -/
theorem exteriorStepMap_mk (i : ℕ) (v w : L.normLattice π (i+1)) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    L.exteriorStepMap D i (exteriorPower.ιMulti κ 2
      ![Submodule.Quotient.mk v, Submodule.Quotient.mk w]) =
      Submodule.Quotient.mk
        ⟨((φ π)⁻¹ ^ (i+1)) • exteriorPower.ιMulti F 2
          ![integralVector (F := F) (v : Fin n → A), integralVector (F := F) (w : Fin n → A)],
          L.scaledWedge_mem D i v w⟩ := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  rw [exteriorStepMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change L.residueWedge D i (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = _
  change L.descendedWedge D i (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = _
  simp only [descendedWedge, LinearMap.liftQ₂_mk] <;> rfl

private theorem exteriorFiltration_succ (i : ℕ) :
    L.exteriorFiltration D (i+1) =
      L.exteriorFiltration D i ⊔ L.latticeWedge D (i+1) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro hj
    by_cases hji : j ≤ i
    · exact (L.latticeWedge_le_exteriorFiltration D hji).trans le_sup_left
    · have he : j = i+1 := by have := Finset.mem_range.mp hj; omega
      subst j
      exact le_sup_right
  · exact sup_le (L.exteriorFiltration_mono D (by omega))
      (L.latticeWedge_le_exteriorFiltration D le_rfl)

/-- Surjectivity follows from the last-level wedge generators. -/
theorem exteriorStepMap_surjective (i : ℕ) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    Function.Surjective (L.exteriorStepMap D i) := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  letI := Module.compHom κ D.reduction
  letI : IsScalarTower A κ (L.ExteriorStepQuotient D i) :=
    ResidueScalars.module_isScalarTower D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
        (L.exteriorFiltrationStep D i) (L.pi_smul_mem_exteriorFiltration D i))
  let f := L.exteriorStepMap D i
  let q := (L.exteriorFiltrationStep D i).mkQ
  let R : Submodule A (L.exteriorFiltration D (i+1)) :=
    ((LinearMap.range f).restrictScalars A).comap q
  let P : Submodule A W := R.map (L.exteriorFiltration D (i+1)).subtype
  have hprev : L.exteriorFiltration D i ≤ P := by
    intro x hx
    refine ⟨⟨x, L.exteriorFiltration_mono D (by omega) hx⟩, ?_, rfl⟩
    change q ⟨x, _⟩ ∈ LinearMap.range f
    have hz : q ⟨x, L.exteriorFiltration_mono D (by omega) hx⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero (L.exteriorFiltrationStep D i)).mpr hx
    rw [hz]
    exact (LinearMap.range f).zero_mem
  have hlast : L.latticeWedge D (i+1) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v, w⟩, rfl⟩
    refine ⟨L.liftedWedge D i v w, ?_, rfl⟩
    change q (L.liftedWedge D i v w) ∈ LinearMap.range f
    exact ⟨exteriorPower.ιMulti κ 2
      ![Submodule.Quotient.mk v, Submodule.Quotient.mk w],
      L.exteriorStepMap_mk D i v w⟩
  have htotal : L.exteriorFiltration D (i+1) ≤ P := by
    rw [L.exteriorFiltration_succ D i]
    exact sup_le hprev hlast
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.exteriorFiltrationStep D i) z
  obtain ⟨y, hy, he⟩ := htotal x.property
  have hyx : y = x := Subtype.ext he
  rw [hyx] at hy
  exact hy

end LocalDensityMass.BasedLattice
