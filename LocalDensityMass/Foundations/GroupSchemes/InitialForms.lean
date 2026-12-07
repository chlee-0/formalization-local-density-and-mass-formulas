import LocalDensityMass.Foundations.GroupSchemes.InitialAdjoint
import LocalDensityMass.Foundations.LatticeTheory.IntegralSymmetrization

/-! Cho2016 Sections3.2/3.4: same dual-integral H0 and phi/psi.
H0 is not identified with full symmetric Hprime or stabilized image Htilde. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

private theorem initialForms_map_mul (M N : Matrix (Fin n) (Fin n) A) :
    (M*N).map (algebraMap A F)=M.map (algebraMap A F)*N.map (algebraMap A F) := by
  simpa only [RingHom.mapMatrix_apply] using (algebraMap A F).mapMatrix.map_mul M N

private theorem initialForms_map_add (M N : Matrix (Fin n) (Fin n) A) :
    (M+N).map (algebraMap A F)=M.map (algebraMap A F)+N.map (algebraMap A F) := by
  simpa only [RingHom.mapMatrix_apply] using (algebraMap A F).mapMatrix.map_add M N

/-- Cho H0(A),inside same full symmetric Hprime, with an integral dual coefficient matrix. -/
def initialForms : Submodule A (VolumeMatrices.symmetricLattice A n) where
  carrier := {C | ∃ Z : Matrix (Fin n) (Fin n) A, C.val=Z*L.gram}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro C D ⟨Z,hC⟩ ⟨W,hD⟩
    refine ⟨Z+W,?_⟩
    change C.val+D.val=(Z+W)*L.gram
    rw [hC,hD,Matrix.add_mul]
  smul_mem' := by
    rintro a C ⟨Z,hC⟩
    refine ⟨a • Z,?_⟩
    change a • C.val=(a • Z)*L.gram
    rw [hC,Matrix.smul_mul]

/-- Exact H0 dual test: integral on L times same h-dual L#. -/
theorem initialForms_iff_dual_integral (C : VolumeMatrices.symmetricLattice A n) :
    C ∈ L.initialForms ↔ ∀ x : Fin n → A, ∀ y ∈ L.dualLattice,
      (C.val.map (algebraMap A F)).toBilin' (fun i => algebraMap A F (x i)) y ∈
        (1 : Submodule A F) := by
  classical
  let φ := algebraMap A F
  let G := L.gram.map φ
  change (∃ Z : Matrix (Fin n) (Fin n) A, C.val=Z*L.gram) ↔ _
  constructor
  · rintro ⟨Z,hC⟩ x y hy
    have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) A => M.map φ) hC
    rw [initialForms_map_mul] at hmap
    have hi : C.val.map φ *ᵥ y ∈ L.embeddedLattice := by
      rw [hmap,← Matrix.mulVec_mulVec]
      exact L.mapped_mulVec_mem Z ((L.mem_dualLattice_iff_mulVec y).mp hy)
    obtain ⟨z,hz⟩ := (L.mem_embeddedLattice _).mp hi
    have he : (C.val.map φ).toBilin' (fun i => φ (x i)) y=φ (dotProduct x z) := by
      rw [Matrix.toBilin'_apply',← hz]
      simp only [dotProduct,map_sum,map_mul,φ]
    rw [he]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  · intro htest
    have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr L.generic_det_ne_zero
    have hGi : G*G⁻¹=1 := Matrix.mul_nonsing_inv G hu
    have hcol (j : Fin n) : ∃ z : Fin n → A,
        (fun i => φ (z i))=(C.val.map φ*G⁻¹).col j := by
      let y := G⁻¹ *ᵥ Pi.single j (1 : F)
      have he : (Pi.single j (1 : F) : Fin n → F) ∈ L.embeddedLattice := by
        apply (L.mem_embeddedLattice _).mpr
        refine ⟨Pi.single j (1 : A),?_⟩
        ext i
        by_cases h : i=j <;> simp [Pi.single_apply,h]
      have hy : y ∈ L.dualLattice := by
        apply (L.mem_dualLattice_iff_mulVec _).mpr
        change G *ᵥ (G⁻¹ *ᵥ Pi.single j (1 : F)) ∈ L.embeddedLattice
        rw [Matrix.mulVec_mulVec,hGi,Matrix.one_mulVec]
        exact he
      have hc (i : Fin n) : ∃ a : A, φ a=(C.val.map φ*G⁻¹).col j i := by
        have hx := htest (Pi.single i (1 : A)) y hy
        have hs : (fun k => φ ((Pi.single i (1 : A) : Fin n → A) k))=Pi.single i (1 : F) := by
          ext k
          by_cases h : k=i <;> simp [Pi.single_apply,h,φ]
        rw [hs,Matrix.toBilin'_apply',single_dotProduct,one_mul] at hx
        change (C.val.map φ *ᵥ (G⁻¹ *ᵥ Pi.single j (1 : F))) i ∈ (1 : Submodule A F) at hx
        rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one] at hx
        exact Submodule.mem_one.mp hx
      choose z hz using hc
      exact ⟨z,funext hz⟩
    choose z hz using hcol
    let Z : Matrix (Fin n) (Fin n) A := fun i j => z j i
    have hZ : Z.map φ=C.val.map φ*G⁻¹ := by
      ext i j
      exact congrFun (hz j) i
    have hF : C.val.map φ=Z.map φ*G := by
      rw [hZ,Matrix.mul_assoc,Matrix.nonsing_inv_mul G hu,mul_one]
    refine ⟨Z,?_⟩
    have hm : C.val.map φ=(Z*L.gram).map φ := by
      rw [initialForms_map_mul]
      exact hF
    ext i j
    exact IsFractionRing.injective A F (congrFun (congrFun hm i) j)

/-- Same source phi0(X)=h composed with X,as an element of dual-integral H0. -/
def initialPhi (X : L.initialEnd) : L.initialForms := by
  refine ⟨⟨X.val.transpose*L.gram*X.val,?_⟩,?_⟩
  · change (X.val.transpose*L.gram*X.val).transpose=X.val.transpose*L.gram*X.val
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,L.gram_symmetric.eq]
    exact (mul_assoc _ _ _).symm
  · obtain ⟨Y,hY⟩ := X.property
    refine ⟨X.val.transpose*Y,?_⟩
    change X.val.transpose*L.gram*X.val=(X.val.transpose*Y)*L.gram
    rw [Matrix.mul_assoc,hY,← Matrix.mul_assoc]

private def initialPsiValue (X : L.initialEnd) : L.initialForms := by
  refine ⟨⟨L.gram*X.val+X.val.transpose*L.gram,?_⟩,?_⟩
  · change (L.gram*X.val+X.val.transpose*L.gram).transpose=L.gram*X.val+X.val.transpose*L.gram
    simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,L.gram_symmetric.eq]
    exact add_comm _ _
  · obtain ⟨Y,hY⟩ := X.property
    refine ⟨Y+X.val.transpose,?_⟩
    change L.gram*X.val+X.val.transpose*L.gram=(Y+X.val.transpose)*L.gram
    rw [hY,Matrix.add_mul]

/-- Same source psi0(X)=h(-,X-)+h(X-,-), with the H0 codomain and A-linearity. -/
def initialPsi : L.initialEnd →ₗ[A] L.initialForms where
  toFun := initialPsiValue L
  map_add' X Y := by
    apply Subtype.ext
    apply Subtype.ext
    change L.gram*(X.val+Y.val)+(X.val+Y.val).transpose*L.gram=
      (L.gram*X.val+X.val.transpose*L.gram)+(L.gram*Y.val+Y.val.transpose*L.gram)
    simp only [Matrix.mul_add,Matrix.transpose_add,Matrix.add_mul]
    abel
  map_smul' a X := by
    apply Subtype.ext
    apply Subtype.ext
    change L.gram*(a • X.val)+(a • X.val).transpose*L.gram=
      a • (L.gram*X.val+X.val.transpose*L.gram)
    simp only [Matrix.mul_smul,Matrix.transpose_smul,Matrix.smul_mul,smul_add]

/-- The exact source quadratic cross term is in same psi image. -/
theorem initialPhi_add (X Y : L.initialEnd) :
    L.initialPhi (X+Y)=L.initialPhi X+L.initialPhi Y+
      L.initialPsi (L.initialAdjoint X*Y) := by
  apply Subtype.ext
  apply Subtype.ext
  have h1 := L.initialAdjoint_gram X
  have h2 : (L.initialAdjoint X).val.transpose*L.gram=L.gram*X.val := by
    have ht := congrArg Matrix.transpose h1
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,L.gram_symmetric.eq] using ht
  have hc1 : L.gram*((L.initialAdjoint X).val*Y.val)=X.val.transpose*L.gram*Y.val := by
    rw [← Matrix.mul_assoc,h1]
  have hc2 : ((L.initialAdjoint X).val*Y.val).transpose*L.gram=Y.val.transpose*L.gram*X.val := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,h2,← Matrix.mul_assoc]
  change (X.val+Y.val).transpose*L.gram*(X.val+Y.val)=
    X.val.transpose*L.gram*X.val+Y.val.transpose*L.gram*Y.val+
      (L.gram*((L.initialAdjoint X).val*Y.val)+
        ((L.initialAdjoint X).val*Y.val).transpose*L.gram)
  rw [hc1,hc2]
  simp only [Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add]
  abel

/-- The source phi is quadratic under the A-action. -/
theorem initialPhi_smul (a : A) (X : L.initialEnd) :
    L.initialPhi (a • X)=(a*a) • L.initialPhi X := by
  apply Subtype.ext
  apply Subtype.ext
  change (a • X.val).transpose*L.gram*(a • X.val)=
    (a*a) • (X.val.transpose*L.gram*X.val)
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

/-- Every generic vector sees phi0(X)(v,w)=h(Xv,Xw). -/
theorem initialPhi_pairing (X : L.initialEnd) (v w : Fin n → F) :
    ((L.initialPhi X).val.val.map (algebraMap A F)).toBilin' v w=
      L.genericPairing (X.val.map (algebraMap A F) *ᵥ v) (X.val.map (algebraMap A F) *ᵥ w) := by
  let φ := algebraMap A F
  change ((X.val.transpose*L.gram*X.val).map φ).toBilin' v w=_
  rw [initialForms_map_mul,initialForms_map_mul]
  have ht : X.val.transpose.map φ=(X.val.map φ).transpose := rfl
  rw [ht]
  simp only [genericPairing,Matrix.toBilin'_apply']
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]

/-- Every generic vector sees psi0(X)(v,w)=h(v,Xw)+h(Xv,w). -/
theorem initialPsi_pairing (X : L.initialEnd) (v w : Fin n → F) :
    ((L.initialPsi X).val.val.map (algebraMap A F)).toBilin' v w=
      L.genericPairing v (X.val.map (algebraMap A F) *ᵥ w)+
        L.genericPairing (X.val.map (algebraMap A F) *ᵥ v) w := by
  let φ := algebraMap A F
  change ((L.gram*X.val+X.val.transpose*L.gram).map φ).toBilin' v w=_
  rw [initialForms_map_add,initialForms_map_mul,initialForms_map_mul]
  have ht : X.val.transpose.map φ=(X.val.map φ).transpose := rfl
  rw [ht]
  simp only [genericPairing,Matrix.toBilin'_apply']
  rw [Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec]
  congr 1
  exact dotProduct_comm _ _
end LocalDensityMass.BasedLattice
