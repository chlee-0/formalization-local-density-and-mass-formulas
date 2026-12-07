import LocalDensityMass.Foundations.Unipotence.UnitriangularAffinePoints
import LocalDensityMass.Geometry.Smoothening.AffineHopf

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.Unitriangular
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory

/-- A nonidentity literal point has a nonzero strict-upper forward coefficient;
the entire inverse array is recovered from its matrix inverse equation. -/
theorem nonzero_entry {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {N : ℕ} (x : Point k N R) (hx : x ≠ 1) :
    ∃ i j : Fin N, i < j ∧ x.val.matrix i j ≠ 0 := by
  classical
  by_contra! h
  have hm : x.val.matrix = 1 := by
    ext i j
    by_cases hji : j ≤ i
    · exact x.property.1 i j hji
    · rw [h i j (lt_of_not_ge hji)]
      simp [Matrix.one_apply,ne_of_lt (lt_of_not_ge hji)]
  have hi : x.val.inverse = 1 := by
    have h := x.val.mul_inverse
    rw [hm,Matrix.one_mul] at h
    exact h
  apply hx
  apply Subtype.ext
  apply NaiveOrthogonal.Point.ext <;> assumption

/-- Least nonzero height, not a supplied flag or least-depth certificate. -/
theorem least_entry {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {N : ℕ} (x : Point k N R) (hx : x ≠ 1) :
    ∃ i j : Fin N, i < j ∧ x.val.matrix i j ≠ 0 ∧
      ∀ a b : Fin N, a < b → b.val-a.val < j.val-i.val → x.val.matrix a b = 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ i j : Fin N, i < j ∧ j.val-i.val = d ∧ x.val.matrix i j ≠ 0 := by
    obtain ⟨i,j,hij,h⟩ := nonzero_entry x hx
    exact ⟨j.val-i.val,i,j,hij,rfl,h⟩
  obtain ⟨i,j,hij,hd,h⟩ := Nat.find_spec hex
  refine ⟨i,j,hij,h,?_⟩
  intro a b hab hlt
  by_contra hn
  have hmin := Nat.find_min' hex ⟨a,b,hab,rfl,hn⟩
  omega

 theorem first_tensor {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (hM : entries M)
    (i j : Fin N) (hij : i < j)
    (hl : ∀ a b : Fin N, a < b → b.val-a.val < j.val-i.val → M a b = 0) :
    (∑ t : Fin N, M i t ⊗ₜ[k] M t j) =
      (1 : R) ⊗ₜ[k] M i j + M i j ⊗ₜ[k] (1 : R) := by
  classical
  have hs : (∑ t ∈ ({i,j} : Finset (Fin N)), M i t ⊗ₜ[k] M t j) =
      ∑ t : Fin N, M i t ⊗ₜ[k] M t j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    have hts : t ≠ i ∧ t ≠ j := by simpa using ht
    have hti := hts.1
    have htj := hts.2
    by_cases hle : t ≤ i
    · rw [hM i t hle]
      simp [Matrix.one_apply,Ne.symm hti]
    · by_cases hge : j ≤ t
      · rw [hM t j hge]
        simp [Matrix.one_apply,htj]
      · have hit : i < t := lt_of_not_ge hle
        have htj' : t < j := lt_of_not_ge hge
        rw [hl i t hit (by omega)]
        simp
  rw [← hs]
  simp [Finset.sum_pair hij.ne,hM i i le_rfl,hM j j le_rfl,Matrix.one_apply]

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] {N : ℕ}
local instance firstUT : GrpObj (object k N) := groupObject k N
variable (f : affine (A := k) R ⟶ object k N) [IsMonHom f]

def universalPoint : Point k N R := affinePointsMulEquiv k N R f

/-- Both universal tensor projections retain the whole matrix comultiplication. -/
theorem universal_comul (i j : Fin N) :
    comultiplication (A := k) R ((universalPoint R f).val.matrix i j) =
      ∑ t : Fin N, (universalPoint R f).val.matrix i t ⊗ₜ[k]
        (universalPoint R f).val.matrix t j := by
  let p : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeLeft
  let q : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeRight
  have he : affineMap (comultiplication (A := k) R) = p*q :=
    affineMap_coordinates R (p*q)
  have h := congrArg (fun x : Point k N (R ⊗[k] R) => x.val.matrix i j)
    (show affinePointsMulEquiv k N (R ⊗[k] R) (affineMap (comultiplication (A := k) R) ≫ f) =
        pointMap Algebra.TensorProduct.includeLeft (universalPoint R f) *
          pointMap Algebra.TensorProduct.includeRight (universalPoint R f) from by
      rw [he,MonObj.mul_comp,map_mul]
      rw [affinePoints_scalar,affinePoints_scalar]
      rfl)
  rw [affinePoints_scalar] at h
  change comultiplication (A := k) R ((universalPoint R f).val.matrix i j) =
    (Matrix.map (universalPoint R f).val.matrix
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R) *
      Matrix.map (universalPoint R f).val.matrix
        (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R)) i j at h
  simpa only [Matrix.mul_apply,Matrix.map_apply,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one] using h

variable [Mono f]
 theorem universal_ne_one (hR : (𝟙 (affine (A := k) R)) ≠ 1) : universalPoint R f ≠ 1 := by
  intro h
  have hf : f = 1 := (affinePointsMulEquiv k N R).injective (h.trans (map_one _).symm)
  apply hR
  apply (cancel_mono f).mp
  simpa only [Category.id_comp,MonObj.one_comp] using hf

local instance firstHopf : HopfAlgebra k R := AffineHopf.hopf (k := k) R
include f
/-- Nontrivial affine unitriangular subgroups produce a nonzero primitive. -/
theorem exists_nonzero_primitive (hR : (𝟙 (affine (A := k) R)) ≠ 1) :
    ∃ r : R, r ≠ 0 ∧ Bialgebra.IsPrimitiveElem k r := by
  obtain ⟨i,j,hij,hn,hl⟩ := least_entry (universalPoint R f) (universal_ne_one R f hR)
  refine ⟨(universalPoint R f).val.matrix i j,hn,?_⟩
  apply (AffineHopf.primitive_iff (k := k) R _).mpr
  rw [universal_comul R f]
  exact first_tensor _ (universalPoint R f).property.1 i j hij hl

end LocalDensityMass.Unitriangular
