import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import LocalDensityMass.Foundations.OrthogonalGroups.FlatOrthogonalClosure
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Infinitesimal lifting for symmetric bilinear isometries when two
and the Gram determinant are units. This does not smoothen the dyadic model. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.NaiveOrthogonal
variable {A : Type*} [CommRing A] {n : ℕ}

/-- Products of matrices with entries in a square-zero ideal vanish. -/
theorem matrix_mul_eq_zero_of_squareZero {B : Type*} [CommRing B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (M N : Matrix (Fin n) (Fin n) B)
    (hM : ∀ j k, M j k ∈ I) (hN : ∀ j k, N j k ∈ I) : M * N = 0 := by
  ext j k
  change ∑ l, M j l * N l k = 0
  apply Finset.sum_eq_zero
  intro l _
  have h := Ideal.mul_mem_mul (hM j l) (hN l k)
  simpa [← pow_two, hI] using h

/-- Multiplication by an arbitrary matrix preserves ideal-valued entries. -/
theorem matrix_mul_mem_right {B : Type*} [CommRing B] (I : Ideal B)
    (M N : Matrix (Fin n) (Fin n) B) (hN : ∀ j k, N j k ∈ I) :
    ∀ j k, (M * N) j k ∈ I := by
  intro j k
  change ∑ l, M j l * N l k ∈ I
  exact I.sum_mem fun l _ => I.mul_mem_left _ (hN l k)

/-- An arbitrary coordinate lift of an invertible matrix is invertible modulo
any nilpotent ideal, including over zero algebras. -/
theorem matrix_isUnit_of_quotient {B : Type*} [CommRing B] (I : Ideal B)
    (hI : IsNilpotent I) (M : Matrix (Fin n) (Fin n) B)
    (hM : IsUnit (M.map (Ideal.Quotient.mk I))) : IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det M).mpr
  have hd : (Ideal.Quotient.mk I) M.det = (M.map (Ideal.Quotient.mk I)).det :=
    RingHom.map_det (Ideal.Quotient.mk I) M
  have hu : IsUnit ((Ideal.Quotient.mk I) M.det) := by
    rw [hd]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hM
  exact (hI.isUnit_quotient_mk_iff).mp hu

/-- Correcting the symmetric Gram error in a square-zero ideal is exact. -/
theorem squareZero_gram_correction {B : Type*} [CommRing B]
    (I : Ideal B) (hI : I ^ 2 = ⊥)
    (H J P : Matrix (Fin n) (Fin n) B) (s : B)
    (hH : H.transpose = H) (hHJ : H * J = 1) (hs : s + s = 1)
    (hE : ∀ j k, (P.transpose * H * P - H) j k ∈ I) :
    let X := s • (J * (P.transpose * H * P - H))
    (P * (1 - X)).transpose * H * (P * (1 - X)) = H := by
  let C := P.transpose * H * P
  let E := C - H
  let X := s • (J * E)
  have hEt : E.transpose = E := by
    simp [E, C, transpose_sub, transpose_mul, hH, mul_assoc]
  have hX : ∀ j k, X j k ∈ I := by
    intro j k
    exact I.mul_mem_left s (matrix_mul_mem_right I J E hE j k)
  have hEX : E * X = 0 := matrix_mul_eq_zero_of_squareZero I hI E X hE hX
  have hHX : H * X = s • E := by
    simp [X, ← mul_assoc, hHJ]
  have hXtH : X.transpose * H = s • E := by
    have h := congrArg Matrix.transpose hHX
    simpa [transpose_mul, hH, transpose_smul, hEt] using h
  have hCX : C * X = s • E := by
    have hc : C = H + E := by dsimp [E]; abel
    rw [hc, add_mul, hHX, hEX, add_zero]
  have hXtC : X.transpose * C = s • E := by
    have hCt : C.transpose = C := by simp [C, transpose_mul, hH, mul_assoc]
    have h := congrArg Matrix.transpose hCX
    simpa [transpose_mul, hCt, transpose_smul, hEt] using h
  have hXX : X.transpose * C * X = 0 := by
    rw [hXtC, smul_mul, hEX, smul_zero]
  change (P * (1 - X)).transpose * H * (P * (1 - X)) = H
  rw [transpose_mul, transpose_sub, transpose_one]
  have hexp : (1 - X.transpose) * P.transpose * H * (P * (1 - X)) =
      C - X.transpose * C - C * X + X.transpose * C * X := by
    dsimp [C]; noncomm_ring
  rw [hexp, hXX, hXtC, hCX, add_zero]
  rw [sub_sub, ← add_smul, hs, one_smul]
  dsimp [E]; abel

/-- Every bilinear isometry over a square-zero quotient lifts when the
Gram and two are invertible. No lifting certificate is supplied. -/
theorem exists_point_lift_squareZero (H : Matrix (Fin n) (Fin n) A)
    {B : Type*} [CommRing B] [Algebra A B]
    (I : Ideal B) (hI : I ^ 2 = ⊥)
    (J : Matrix (Fin n) (Fin n) B) (s : B)
    (hH : H.transpose = H)
    (hHJ : H.map (algebraMap A B) * J = 1) (hs : s + s = 1)
    (x : Point H (B ⧸ I)) : ∃ y : Point H B, y.map H (Ideal.Quotient.mkₐ A I) = x := by
  classical
  let q := Ideal.Quotient.mkₐ A I
  let P : Matrix (Fin n) (Fin n) B := fun j k =>
    (Ideal.Quotient.mk_surjective (x.matrix j k)).choose
  have hP : P.map q = x.matrix := by
    ext j k
    exact (Ideal.Quotient.mk_surjective (x.matrix j k)).choose_spec
  let G := H.map (algebraMap A B)
  let E := P.transpose * G * P - G
  have hE : ∀ j k, E j k ∈ I := by
    intro j k
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hm : E.map q = 0 := by
      have hc : q ∘ algebraMap A B = algebraMap A (B ⧸ I) := funext q.commutes
      simp only [E, G, Matrix.map_sub q (map_sub q), Matrix.map_mul, transpose_map, map_map, hc, hP,
        x.gram_eq, sub_self]
    exact congrArg (fun M => M j k) hm
  let X := s • (J * E)
  let M := P * (1 - X)
  have hX : X.map q = 0 := by
    ext j k
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact I.mul_mem_left s (matrix_mul_mem_right I J E hE j k)
  have hM : M.map q = x.matrix := by
    simp only [M, Matrix.map_mul, Matrix.map_sub q (map_sub q), Matrix.map_one q (map_zero q) (map_one q),
      hX, sub_zero, mul_one, hP]
  have hu : IsUnit M := matrix_isUnit_of_quotient I ⟨2, hI⟩ M (by
    change IsUnit (M.map q)
    rw [hM]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse x.mul_inverse))
  let y : Point H B := {
    matrix := M
    inverse := M⁻¹
    mul_inverse := mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    inverse_mul := nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    gram_eq := squareZero_gram_correction I hI G J P s
      (by simp [G, ← transpose_map, hH]) hHJ hs hE }
  refine ⟨y, ?_⟩
  apply Point.ext H
  · exact hM
  · have hy := (y.map H q).mul_inverse
    change M.map q * (y.map H q).inverse = 1 at hy
    rw [hM] at hy
    rw [← one_mul ((y.map H q).inverse), ← x.inverse_mul, mul_assoc, hy, mul_one]

/-- Finite polynomial coordinates and finitely many literal equations give
finite presentation over an arbitrary commutative base. -/
theorem finitePresentation (H : Matrix (Fin n) (Fin n) A) :
    Algebra.FinitePresentation A (Ring H) := by
  apply Algebra.FinitePresentation.quotient
  exact Submodule.fg_span (Set.finite_range _)

/-- Formal smoothness of the represented h group where two and the
Gram determinant are units. This is not a statement over a dyadic DVR. -/
theorem formallySmooth (H : Matrix (Fin n) (Fin n) A)
    (hH : H.transpose = H) (hdet : IsUnit H.det) (h2 : IsUnit (2 : A)) :
    Algebra.FormallySmooth A (Ring H) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  let G := H.map (algebraMap A B)
  let J := H⁻¹.map (algebraMap A B)
  let s := algebraMap A B (↑(h2.unit⁻¹) : A)
  have hHJ : G * J = 1 := by
    simpa [G, J, ← Matrix.map_mul] using
      congrArg (fun M => M.map (algebraMap A B)) (mul_nonsing_inv H hdet)
  have hs : s + s = 1 := by
    have hh : (↑(h2.unit⁻¹) : A) + ↑(h2.unit⁻¹) = 1 := by
      have hu : (h2.unit : A) * (↑(h2.unit⁻¹) : A) = 1 := Units.mul_inv h2.unit
      rw [h2.unit_spec] at hu
      simpa only [two_mul] using hu
    simpa [s, ← map_add] using congrArg (algebraMap A B) hh
  obtain ⟨y, hy⟩ := exists_point_lift_squareZero H I hI J s hH hHJ hs (represented H f)
  refine ⟨lift H y, ?_⟩
  apply (represented H).injective
  rw [represented_natural, represented_lift, hy]

/-- The affine h group is smooth when two and its Gram are
invertible, with no field, domain or rank-positivity condition. -/
theorem smooth (H : Matrix (Fin n) (Fin n) A)
    (hH : H.transpose = H) (hdet : IsUnit H.det) (h2 : IsUnit (2 : A)) :
    Algebra.Smooth A (Ring H) :=
  ⟨formallySmooth H hH hdet h2, finitePresentation H⟩

/-- Scheme smoothness uses the very same polynomial-quotient representation. -/
theorem projection_smooth (H : Matrix (Fin n) (Fin n) A)
    (hH : H.transpose = H) (hdet : IsUnit H.det) (h2 : IsUnit (2 : A)) :
    Smooth (projection H) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (smooth H hH hdet h2)
end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.NaiveOrthogonal
open scoped TensorProduct
variable {A : Type*} [CommRing A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (K : Type*) [CommRing K] [Algebra A K]

/-- The literal scalar-extended coordinate ring is formally smooth when the
Gram determinant and two become units in the coefficient algebra. -/
theorem tensor_formallySmooth (hH : H.transpose = H)
    (hdet : IsUnit (H.map (algebraMap A K)).det) (h2 : IsUnit (2 : K)) :
    Algebra.FormallySmooth K (K ⊗[A] Ring H) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  letI : Algebra A B := (algebraMap K B).comp (algebraMap A K) |>.toAlgebra
  letI : IsScalarTower A K B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let H' := H.map (algebraMap A K)
  let J := H'⁻¹.map (algebraMap K B)
  let s := algebraMap K B (↑(h2.unit⁻¹) : K)
  have hHJ : H.map (algebraMap A B) * J = 1 := by
    have hh := congrArg (fun M => M.map (algebraMap K B)) (mul_nonsing_inv H' hdet)
    have ht : algebraMap K B ∘ algebraMap A K = algebraMap A B :=
      funext (fun a => (IsScalarTower.algebraMap_apply A K B a).symm)
    simpa [H', J, Matrix.map_mul, Matrix.map_map, ht] using hh
  have hs : s + s = 1 := by
    have hu : (h2.unit : K) * (↑(h2.unit⁻¹) : K) = 1 := Units.mul_inv h2.unit
    rw [h2.unit_spec] at hu
    have hh : (↑(h2.unit⁻¹) : K) + ↑(h2.unit⁻¹) = 1 := by
      simpa only [two_mul] using hu
    simpa [s, ← map_add] using congrArg (algebraMap K B) hh
  let fA : Ring H →ₐ[A] B ⧸ I := (f.restrictScalars A).comp Algebra.TensorProduct.includeRight
  obtain ⟨y, hy⟩ := exists_point_lift_squareZero H I hI J s hH hHJ hs (represented H fA)
  let g : K ⊗[A] Ring H →ₐ[K] B :=
    Algebra.TensorProduct.lift (Algebra.ofId K B) (lift H y) (fun _ _ => Commute.all _ _)
  refine ⟨g, ?_⟩
  apply Algebra.TensorProduct.ext
  · ext
  · have h : (Ideal.Quotient.mkₐ A I).comp (lift H y) = fA := by
      apply (represented H).injective
      rw [represented_natural, represented_lift, hy]
    ext r
    have hr := AlgHom.congr_fun h r
    change (Ideal.Quotient.mk I) (lift H y r) = f (1 ⊗ₜ[A] r) at hr
    simpa [g] using hr

/-- Smoothness of the tensor coordinate algebra, not a supplied
generic-fiber identification or model formulation. -/
theorem tensor_smooth (hH : H.transpose = H)
    (hdet : IsUnit (H.map (algebraMap A K)).det) (h2 : IsUnit (2 : K)) :
    Algebra.Smooth K (K ⊗[A] Ring H) := by
  letI := finitePresentation H
  exact ⟨tensor_formallySmooth H K hH hdet h2, inferInstance⟩
end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
open scoped TensorProduct
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [CharZero F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Source nondegeneracy derives generic h group smoothness. -/
theorem genericOrthogonal_smooth :
    Algebra.Smooth F (F ⊗[A] NaiveOrthogonal.Ring L.gram) :=
  NaiveOrthogonal.tensor_smooth L.gram F L.gram_symmetric.eq
    (isUnit_iff_ne_zero.mpr L.generic_det_ne_zero)
    (isUnit_iff_ne_zero.mpr (by norm_num))
end LocalDensityMass.BasedLattice

namespace LocalDensityMass.NaiveOrthogonal
universe u
open scoped TensorProduct
open CategoryTheory.Limits
variable {A : Type u} [CommRing A] [IsDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

omit [IsDomain A] [IsFractionRing A F] in
/-- Removing A-torsion preserves the proved smooth generic coordinate algebra. -/
theorem flatClosure_tensor_smooth (hH : H.transpose = H)
    (hdet : (H.map (algebraMap A F)).det ≠ 0) (h2 : (2 : F) ≠ 0) :
    Algebra.Smooth F (F ⊗[A] FlatClosureRing H F) := by
  letI := tensor_smooth H F hH (isUnit_iff_ne_zero.mpr hdet) (isUnit_iff_ne_zero.mpr h2)
  exact Algebra.Smooth.of_equiv (R := F) (A := F ⊗[A] Ring H) (flatClosureGenericEquiv H F).symm

omit [IsDomain A] [IsFractionRing A F] in
/-- The literal Spec generic-fiber projection is smooth. The tensor orientation
is that of Mathlib's affine pullback, not an abstract replacement fiber. -/
theorem genericProjection_smooth (hH : H.transpose = H)
    (hdet : (H.map (algebraMap A F)).det ≠ 0) (h2 : (2 : F) ≠ 0) :
    Smooth (pullback.snd (projection H)
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) := by
  letI := tensor_smooth H F hH (isUnit_iff_ne_zero.mpr hdet) (isUnit_iff_ne_zero.mpr h2)
  letI : Algebra F (Ring H ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  let e : F ⊗[A] Ring H ≃ₐ[F] Ring H ⊗[A] F := {
    __ := (Algebra.TensorProduct.comm A F (Ring H)).toRingEquiv
    commutes' := fun _ => rfl }
  letI := Algebra.Smooth.of_equiv (R := F) (A := F ⊗[A] Ring H) (B := Ring H ⊗[A] F) e
  haveI ht : Smooth (Spec.map (CommRingCat.ofHom (R := F) (S := Ring H ⊗[A] F)
      (Algebra.TensorProduct.includeRight : F →ₐ[A] Ring H ⊗[A] F).toRingHom)) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hs := MorphismProperty.comp_mem @Smooth _ _
    (SmoothOfRelativeDimension.smooth 0 (pullbackSpecIso A (Ring H) F).hom) ht
  exact (congrArg (fun f : pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A (Ring H))))
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) ⟶ Spec (CommRingCat.of F) =>
        Smooth f) (pullbackSpecIso_hom_snd A (Ring H) F)).mp hs

omit [IsDomain A] [IsFractionRing A F] in
/-- The flat closure has the same smooth generic fiber. This conclusion
requires no eq2a formulation or smoothening theorem. -/
theorem flatClosureGenericProjection_smooth (hH : H.transpose = H)
    (hdet : (H.map (algebraMap A F)).det ≠ 0) (h2 : (2 : F) ≠ 0) :
    Smooth (pullback.snd (flatClosureProjection H F)
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) := by
  letI := flatClosure_tensor_smooth H F hH hdet h2
  letI : Algebra F (FlatClosureRing H F ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  let e : F ⊗[A] FlatClosureRing H F ≃ₐ[F] FlatClosureRing H F ⊗[A] F := {
    __ := (Algebra.TensorProduct.comm A F (FlatClosureRing H F)).toRingEquiv
    commutes' := fun _ => rfl }
  letI := Algebra.Smooth.of_equiv (R := F) (A := F ⊗[A] FlatClosureRing H F)
    (B := FlatClosureRing H F ⊗[A] F) e
  haveI ht : Smooth (Spec.map (CommRingCat.ofHom (R := F) (S := FlatClosureRing H F ⊗[A] F)
      (Algebra.TensorProduct.includeRight : F →ₐ[A] FlatClosureRing H F ⊗[A] F).toRingHom)) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hs := MorphismProperty.comp_mem @Smooth _ _
    (SmoothOfRelativeDimension.smooth 0 (pullbackSpecIso A (FlatClosureRing H F) F).hom) ht
  exact (congrArg (fun f : pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A (FlatClosureRing H F))))
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) ⟶ Spec (CommRingCat.of F) =>
        Smooth f) (pullbackSpecIso_hom_snd A (FlatClosureRing H F) F)).mp hs
end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
universe u
open CategoryTheory.Limits
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [CharZero F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Source generic-fiber smoothness, with symmetry, inverse and two
invertibility all derived from the lattice and characteristic-zero field. -/
theorem genericOrthogonalProjection_smooth :
    Smooth (pullback.snd (NaiveOrthogonal.projection L.gram)
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) :=
  NaiveOrthogonal.genericProjection_smooth L.gram F L.gram_symmetric.eq
    L.generic_det_ne_zero (by norm_num)

/-- Source flat-closure generic-fiber smoothness needed by smoothening. -/
theorem flatClosureGenericOrthogonalProjection_smooth :
    Smooth (pullback.snd (NaiveOrthogonal.flatClosureProjection L.gram F)
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) :=
  NaiveOrthogonal.flatClosureGenericProjection_smooth L.gram F L.gram_symmetric.eq
    L.generic_det_ne_zero (by norm_num)
end LocalDensityMass.BasedLattice
