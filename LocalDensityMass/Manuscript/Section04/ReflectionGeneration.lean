import LocalDensityMass.Foundations.OrthogonalGroups.UnramifiedBinaryFamily
import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointGroup
import LocalDensityMass.Geometry.Components.ComponentSchemes.IntegralComponentGeneration
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.UnramifiedReflection

/-! The canonical reflections generate the terminal geometric component group
(`prop3a`). Apply Wall factorization after lifting a point over a finite étale
extension of the valuation ring. Binary factors lie in the geometric identity
component, and line factors contribute the supported reflection classes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance choGeometricGroup (m : ℕ) : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m
local instance choComponentGroup (m : ℕ) : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m
variable (O : Type u) [CommRing O] [Algebra A O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]

/-- Every receiving integral point has an ordered product of the same
supported canonical components. All receiving lattice/rank inputs
are derived, and no unramified generation certificate is supplied. -/
theorem localEtaleIsometryComponent_product (m : ℕ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (g : NaiveOrthogonal.Point L.gram O),
      ∃ indices : List {i : ℕ // i ∈ L.residualIndices D},
        (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod =
          L.smoothIsometryComponentHom D O m ρ g := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  intro ρ g
  let native := L.localEtaleLattice (O := O)
  let hp := LocalEtaleResidue.localUniformizer_irreducible D.uniformizer
    D.uniformizer_irreducible.ne_zero D.uniformizer_irreducible.maximalIdeal_eq (O := O)
  let h : NaiveOrthogonal.Point native.gram O →* L.geometricComponentGroup D m :=
    (L.smoothIsometryComponentHom D O m ρ).comp (L.localEtalePointEquiv (O := O)).symm.toMonoidHom
  have unary (i : ℕ) (v : native.normLattice (algebraMap A O D.uniformizer) i)
      (hv : IsUnit (native.integralQValue (algebraMap A O D.uniformizer) i v)) :
      ∃ hi : i ∈ L.residualIndices D,
        h (native.integralReflectionNaivePoint (algebraMap A O D.uniformizer) i hp.ne_zero v hv) =
          L.reflectionComponentElement D m i hi := by
    obtain ⟨hi, he⟩ := L.localEtale_integralReflection_component D m i ρ v hv
    refine ⟨hi, ?_⟩
    change L.componentProjection D m _ = _
    rw [L.smoothIsometryGeometricHom_eq]
    exact he
  have binary {g : NaiveOrthogonal.Point native.gram O}
      (B : native.WallMinimumData (algebraMap A O D.uniformizer) g) (hr : B.rank = 2) :
      h (B.point native (algebraMap A O D.uniformizer) hp.ne_zero) = 1 := by
    change L.smoothIsometryComponentHom D O m ρ _ = 1
    rw [← (L.smoothIsometryComponentHom D O m ρ).map_one]
    change L.componentProjection D m _ = L.componentProjection D m _
    apply (L.componentProjection_eq_iff D m _ _).mpr
    rw [L.smoothIsometryGeometricHom_eq, L.smoothIsometryGeometricHom_eq]
    exact L.localEtaleBinary_identity_component D B hr m ρ _
  obtain ⟨l, hl, hf, _⟩ := native.exists_integralWallFactorization
    (algebraMap A O D.uniformizer) hp (L.localEtalePointEquiv g)
  have main : ∀ l : List (NaiveOrthogonal.Point native.gram O),
      (∀ u ∈ l, native.IsIntegralWallFactor (algebraMap A O D.uniformizer) hp.ne_zero u) →
      ∃ indices : List {i : ℕ // i ∈ L.residualIndices D},
        (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod =
          (l.map h).prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons u l ih =>
      intro hf
      obtain ⟨indices, hi⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem u hx))
      rcases hf u List.mem_cons_self with ⟨i, v, hv, rfl⟩ | ⟨g, B, hr, rfl⟩
      · obtain ⟨hs, he⟩ := unary i v hv
        refine ⟨⟨i, hs⟩ :: indices, ?_⟩
        simp only [List.map_cons, List.prod_cons, hi, he]
      · refine ⟨indices, ?_⟩
        simp only [List.map_cons, List.prod_cons, binary B hr, one_mul, hi]
  obtain ⟨indices, hi⟩ := main l hf
  refine ⟨indices, ?_⟩
  rw [← MonoidHom.map_list_prod, hl] at hi
  change _ = L.smoothIsometryComponentHom D O m ρ
    ((L.localEtalePointEquiv (O := O)).symm (L.localEtalePointEquiv g)) at hi
  rw [MulEquiv.symm_apply_apply] at hi
  exact hi

/-- In `prop3a`, every geometric component at the terminal stage is an ordered product
of supported canonical reflections. Wall factorization is applied to a point lifted
over a finite étale extension of the valuation ring. -/
theorem component_product (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (c : L.geometricComponentGroup D m) :
    ∃ indices : List {i : ℕ // i ∈ L.residualIndices D},
      (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod = c := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  obtain ⟨p, hp, hf, he, hl, hd, hD, hc, ρ, hker, g, hg⟩ :=
    L.component_finiteEtaleIntegral_lift D m hm c
  letI := hf
  letI := he
  letI := hl
  let q := (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m (AdjoinRoot p)) g
  have hq : L.isometryAlgebraMap D m (AdjoinRoot p) q = g :=
    (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m (AdjoinRoot p)).symm_apply_apply g
  obtain ⟨indices, hi⟩ := L.localEtaleIsometryComponent_product D (AdjoinRoot p) m ρ q
  refine ⟨indices, ?_⟩
  change _ = L.componentProjection D m _ at hi
  rw [L.smoothIsometryGeometricHom_eq, hq, hg] at hi
  exact hi

/-- The supported canonical reflections generate the geometric component group at the terminal stage. -/
theorem reflectionGeneratedSubgroup_eq_top (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.reflectionGeneratedSubgroup D m = ⊤ := by
  apply top_unique
  intro c _
  obtain ⟨indices, hi⟩ := L.component_product D m hm c
  rw [← hi]
  clear hi
  induction indices with
  | nil => exact Subgroup.one_mem _
  | cons i indices ih =>
    rw [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) ih
/-- The image of the integral points meets every geometric component at the terminal stage. -/
theorem integralComponent_surjective (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Function.Surjective (L.integralIsometryComponentHom D m) := by
  intro c
  have hc : c ∈ (L.integralIsometryComponentHom D m).range := by
    rw [L.integralIsometryComponent_range D m, L.reflectionGeneratedSubgroup_eq_top D m hm]
    trivial
  exact hc

/-- Geometric generation detects an automorphism on every component,
using only its values on the supported canonical reflections. -/
theorem component_fixed (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (f : MulAut (L.geometricComponentGroup D m))
    (hf : ∀ (i : ℕ) (hi : i ∈ L.residualIndices D),
      f (L.reflectionComponentElement D m i hi) = L.reflectionComponentElement D m i hi)
    (c : L.geometricComponentGroup D m) : f c = c := by
  obtain ⟨indices, hi⟩ := L.component_product D m hm c
  rw [← hi]
  clear hi
  induction indices with
  | nil => exact f.map_one
  | cons i indices ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, hf, ih]

/-- The left Galois action on the terminal component group is trivial, since it fixes
the canonical reflections that generate the group. -/
theorem galoisComponent_fixed (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    L.galoisComponentRepresentation D m σ c = c := by
  apply L.component_fixed D m hm
  intro i hi
  letI := L.galoisComponentAction D m
  change σ • L.reflectionComponentElement D m i hi = L.reflectionComponentElement D m i hi
  exact L.galoisComponentAction_reflection D m i σ hi

/-- The q-power Frobenius fixes every terminal component. -/
theorem frobeniusComponent_fixed (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (c : L.geometricComponentGroup D m) :
    L.frobeniusComponentMulEquiv D m c = c := by
  apply L.component_fixed D m hm
  exact L.frobeniusComponentMulEquiv_reflection D m
end LocalDensityMass.BasedLattice
