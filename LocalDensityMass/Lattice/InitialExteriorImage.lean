import LocalDensityMass.Lattice.ExteriorFiltration
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Initial exterior image. No injectivity or physical-JL determinant is assumed. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

private def initialNormIntegralVector : L.normLattice D.uniformizer 0 →ₗ[A] (Fin n → F) where
  toFun x := fun j => algebraMap A F (x.val j)
  map_add' x y := by ext j; simp
  map_smul' a x := by ext j; simp [Algebra.smul_def]

private def initialFieldWedgeOverA :
    (Fin n → F) [⋀^Fin 2]→ₗ[A] (⋀[F]^2 (Fin n → F)) :=
  { ((exteriorPower.ιMulti F 2 :
      (Fin n → F) [⋀^Fin 2]→ₗ[F] (⋀[F]^2 (Fin n → F))).toMultilinearMap.restrictScalars A) with
    map_eq_zero_of_eq' := by
      intro v i j h hij
      exact (exteriorPower.ιMulti F 2).map_eq_zero_of_eq v h hij }

/-- The A-linear map from the exterior square of the B0. -/
def initialExteriorMap :
    (⋀[A]^2 (L.normLattice D.uniformizer 0)) →ₗ[A] (⋀[F]^2 (Fin n → F)) :=
  exteriorPower.alternatingMapLinearEquiv
    ((initialFieldWedgeOverA (A:=A) (F:=F) (n:=n)).compLinearMap
      (L.initialNormIntegralVector D))

/-- Both vector legs and the coefficient embedding are retained. -/
theorem initialExteriorMap_wedge
    (v w : L.normLattice D.uniformizer 0) :
    L.initialExteriorMap D (exteriorPower.ιMulti A 2 ![v,w]) =
      exteriorPower.ιMulti F 2
        ![fun j => algebraMap A F (v.val j),fun j => algebraMap A F (w.val j)] := by
  rw [initialExteriorMap,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti F 2
    (fun i => L.initialNormIntegralVector D (![v,w] i)) = _
  apply congrArg (exteriorPower.ιMulti F 2)
  funext i
  fin_cases i <;> rfl

private theorem initialExteriorMap_range_wedge :
    LinearMap.range (L.initialExteriorMap D) = L.latticeWedge D 0 := by
  classical
  simp only [latticeWedge,pow_zero,one_smul]
  apply le_antisymm
  · rw [LinearMap.range_eq_map,
      ← exteriorPower.ιMulti_span A 2 (L.normLattice D.uniformizer 0),Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,rfl⟩ := hz
    have hv : v = ![v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv,L.initialExteriorMap_wedge D]
    exact Submodule.subset_span ⟨(v 0,v 1),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    exact ⟨exteriorPower.ιMulti A 2 ![v,w],L.initialExteriorMap_wedge D v w⟩

/-- The entire initial filtration is the image of wedge_A^2 B0.
This identifies the image only;injectivity and a basis/frame remain separate. -/
theorem initialExteriorMap_range :
    LinearMap.range (L.initialExteriorMap D) = L.exteriorFiltration D 0 := by
  have hzero : L.exteriorFiltration D 0 = L.latticeWedge D 0 := by
    apply le_antisymm ?_ (L.latticeWedge_le_exteriorFiltration D le_rfl)
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    have hj0 : j = 0 := by
      have h := Finset.mem_range.mp hj
      omega
    subst j
    exact le_rfl
  rw [hzero]
  exact L.initialExteriorMap_range_wedge D
end LocalDensityMass.BasedLattice
