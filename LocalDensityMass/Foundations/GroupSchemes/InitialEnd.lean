import LocalDensityMass.Lattice.ModularLattice
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! Cho2016 Section3.2: the same initial endomorphism lattice.
No stabilized T/H,Cho group/model comparison or volume statement is supplied. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- The initial integral algebra, with an integral conjugate by Gram.
The next theorem identifies it with preservation of same dual. -/
def initialEnd : Subalgebra A (Matrix (Fin n) (Fin n) A) where
  carrier := {X | ∃ Y : Matrix (Fin n) (Fin n) A, L.gram*X=Y*L.gram}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro X Z ⟨Y,hX⟩ ⟨W,hZ⟩
    refine ⟨Y+W,?_⟩
    simpa only [mul_add,add_mul] using congrArg₂ (fun a b => a+b) hX hZ
  mul_mem' := by
    rintro X Z ⟨Y,hX⟩ ⟨W,hZ⟩
    refine ⟨Y*W,?_⟩
    calc
      L.gram*(X*Z)=(L.gram*X)*Z := (mul_assoc _ _ _).symm
      _=(Y*L.gram)*Z := congrArg (fun a => a*Z) hX
      _=Y*(L.gram*Z) := mul_assoc _ _ _
      _=Y*(W*L.gram) := congrArg (fun a => Y*a) hZ
      _=(Y*W)*L.gram := (mul_assoc _ _ _).symm
  algebraMap_mem' a := ⟨algebraMap A (Matrix (Fin n) (Fin n) A) a,
    (Algebra.commutes a L.gram).symm⟩

/-- Exact Cho T0: preserve the h-dual lattice in same generic space. -/
theorem initialEnd_iff_dual_preserving (X : Matrix (Fin n) (Fin n) A) :
    X ∈ L.initialEnd ↔
      ∀ v ∈ L.dualLattice, X.map (algebraMap A F) *ᵥ v ∈ L.dualLattice := by
  classical
  let φ := algebraMap A F
  let G := L.gram.map φ
  let U := X.map φ
  have hmap (M N : Matrix (Fin n) (Fin n) A) :
      (M*N).map φ=M.map φ*N.map φ := by
    simpa only [RingHom.mapMatrix_apply] using φ.mapMatrix.map_mul M N
  change (∃ Y : Matrix (Fin n) (Fin n) A, L.gram*X=Y*L.gram) ↔ _
  constructor
  · rintro ⟨Y,hY⟩ v hv
    have hF : G*U=Y.map φ*G := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) A => M.map φ) hY
      rw [hmap,hmap] at h
      exact h
    apply (L.mem_dualLattice_iff_mulVec _).mpr
    have hi := (L.mem_dualLattice_iff_mulVec v).mp hv
    change G *ᵥ (U *ᵥ v) ∈ L.embeddedLattice
    have he : G *ᵥ (U *ᵥ v)=Y.map φ *ᵥ (G *ᵥ v) := by
      rw [Matrix.mulVec_mulVec,hF,← Matrix.mulVec_mulVec]
    rw [he]
    exact L.mapped_mulVec_mem Y hi
  · intro hpres
    have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr L.generic_det_ne_zero
    have hGi : G*G⁻¹=1 := Matrix.mul_nonsing_inv G hu
    have hcol (j : Fin n) : ∃ y : Fin n → A,
        (fun i => φ (y i))=(G*U*G⁻¹).col j := by
      let z := G⁻¹ *ᵥ Pi.single j (1 : F)
      have he : (Pi.single j (1 : F) : Fin n → F) ∈ L.embeddedLattice := by
        apply (L.mem_embeddedLattice _).mpr
        refine ⟨Pi.single j (1 : A),?_⟩
        ext i
        by_cases h : i=j <;> simp [Pi.single_apply,h]
      have hz : z ∈ L.dualLattice := by
        apply (L.mem_dualLattice_iff_mulVec _).mpr
        change G *ᵥ (G⁻¹ *ᵥ Pi.single j (1 : F)) ∈ L.embeddedLattice
        rw [Matrix.mulVec_mulVec,hGi,Matrix.one_mulVec]
        exact he
      have hi := (L.mem_dualLattice_iff_mulVec _).mp (hpres z hz)
      change G *ᵥ (U *ᵥ (G⁻¹ *ᵥ Pi.single j (1 : F))) ∈ L.embeddedLattice at hi
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_single_one] at hi
      exact (L.mem_embeddedLattice _).mp hi
    choose y hy using hcol
    let Y : Matrix (Fin n) (Fin n) A := fun i j => y j i
    have hY : Y.map φ=G*U*G⁻¹ := by
      ext i j
      exact congrFun (hy j) i
    have hF : G*U=Y.map φ*G := by
      rw [hY,Matrix.mul_assoc,Matrix.nonsing_inv_mul G hu,mul_one]
    refine ⟨Y,?_⟩
    have hm : (L.gram*X).map φ=(Y*L.gram).map φ := by
      rw [hmap,hmap]
      exact hF
    ext i j
    exact IsFractionRing.injective A F (congrFun (congrFun hm i) j)

/-- Nonzero Gram determinant gives a full-rank denominator bound for T0. -/
theorem initialEnd_gramBound : L.gram.det≠0 ∧
    ∀ X : Matrix (Fin n) (Fin n) A, L.gram.det • X ∈ L.initialEnd := by
  constructor
  · have hm := (algebraMap A F).map_det L.gram
    simp only [RingHom.mapMatrix_apply] at hm
    intro hz
    exact L.generic_det_ne_zero (by rw [← hm,hz,map_zero])
  · intro X
    change ∃ Y : Matrix (Fin n) (Fin n) A, L.gram*(L.gram.det • X)=Y*L.gram
    refine ⟨L.gram*X*L.gram.adjugate,?_⟩
    calc
      L.gram*(L.gram.det • X)=L.gram.det • (L.gram*X) := Matrix.mul_smul _ _ _
      _=(L.gram*X)*(L.gram.det • (1 : Matrix (Fin n) (Fin n) A)) := by
        rw [Matrix.mul_smul,mul_one]
      _=(L.gram*X)*(L.gram.adjugate*L.gram) := by rw [Matrix.adjugate_mul]
      _=(L.gram*X*L.gram.adjugate)*L.gram := (mul_assoc _ _ _).symm
end LocalDensityMass.BasedLattice
