import LocalDensityMass.Geometry.Smoothening.CotangentFaithfulDescent

/-! Density of integral lifts reflects divided second-order relations at
the same full-family center. This supplies the density step in the permissible
dilatation argument, without asserting the remaining adapted-presentation or
torsion-length estimate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass

namespace PermissibleCenterRelations
universe u v w
variable {A : Type u} [CommRing A] {P : Type v} [CommRing P] [Algebra A P]
  {O : Type w} [CommRing O] [Algebra A O] [Module.IsTorsionFree A O]

omit [Module.IsTorsionFree A O] in
/-- Squared center equations become divisible by the square of the scalar. -/
theorem square_image_dvd (f : P →ₐ[A] O) (J : Ideal P) (π : A)
    (hJ : ∀ r ∈ J, algebraMap A O π ∣ f r) {h : P} (hh : h ∈ J ^ 2) :
    algebraMap A O π ^ 2 ∣ f h := by
  have hj : J.map f.toRingHom ≤ Ideal.span ({algebraMap A O π} : Set O) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    exact Ideal.mem_span_singleton.mpr (hJ r hr)
  have hm := Ideal.mem_map_of_mem f.toRingHom hh
  rw [Ideal.map_pow] at hm
  have hs := (pow_le_pow_left' hj 2) hm
  rw [Ideal.span_singleton_pow] at hs
  exact Ideal.mem_span_singleton.mp hs

/-- Cancellation of the scalar removes one order of divisibility. -/
theorem divided_square_image_dvd [IsDomain A] (f : P →ₐ[A] O) (J : Ideal P) (π : A)
    (hπ : π ≠ 0) (hJ : ∀ r ∈ J, algebraMap A O π ∣ f r) {g : P}
    (hg : algebraMap A P π * g ∈ J ^ 2) : algebraMap A O π ∣ f g := by
  obtain ⟨b, hb⟩ := square_image_dvd f J π hJ hg
  refine ⟨b, ?_⟩
  apply smul_right_injective O hπ
  simp only [Algebra.smul_def]
  simpa only [map_mul, f.commutes, pow_two, mul_assoc] using hb

end PermissibleCenterRelations

namespace AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]
variable (k : Type u) [Field k] [Algebra A k]
variable (π : A) (hπ : Irreducible π)
  (hk : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)

local instance closureAlgebra : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance closureSMulA : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance closureSMulk : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)

include hπ hk in
/-- All center equations, rather than only the chosen generators, divide
at every finite étale point. Local products supply the divisions. -/
theorem Dilatation.etale_integralIdeal_dvd {O : Type u} [CommRing O] [Algebra A O]
    [Module.Finite A O] [Algebra.Etale A O]
    (x : affine (A := A) O ⟶ affine (A := A) R) {r : R}
    (hr : r ∈ Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)) :
    algebraMap A O π ∣ coordinates R x r := by
  have hg := Dilatation.etale_centerCondition (A := A) R k π hπ hk x
  have hj : Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) ≤
      (Ideal.span ({algebraMap A O π} : Set O)).comap (coordinates R x).toRingHom := by
    rw [← Dilatation.generators_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hg j)
  exact Ideal.mem_span_singleton.mp (hj hr)

omit [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Algebra.FiniteType A R] in
/-- Exact evaluation criterion for the integral preimage of the same geometric ideal. -/
theorem Dilatation.mem_integralIdeal_iff (g : R) :
    g ∈ Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) ↔
      ∀ x : Lift (A := A) R (AlgebraicClosure k),
        x.reduction (coordinates R x.point g) = 0 := by
  change residueFiberMap (A := A) R k (AlgebraicClosure k) (1 ⊗ₜ[A] g) ∈
    ideal (A := A) R (AlgebraicClosure k) ↔ _
  simp only [residueFiberMap, fiberMap, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply, mem_ideal, evaluation_tmul, one_mul]

include hπ hk in
/-- Lift density and scalar cancellation reflect divided square relations.
No kernel of a nonlocal field reduction is identified with the principal ideal. -/
theorem Dilatation.divided_square_mem {g : R}
    (hg : algebraMap A R π * g ∈
      Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) ^ 2) :
    g ∈ Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) := by
  rw [Dilatation.mem_integralIdeal_iff]
  intro x
  letI : Module.IsTorsionFree A x.O := LocalEtaleResidue.scalarTorsionFree
  have hd := PermissibleCenterRelations.divided_square_image_dvd
    (coordinates R x.point) (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k))
    π hπ.ne_zero (fun r hr => Dilatation.etale_integralIdeal_dvd R k π hπ hk x.point hr) hg
  obtain ⟨b, hb⟩ := hd
  have hz : algebraMap A (AlgebraicClosure k) π = 0 := by
    have hp : algebraMap A k π = 0 := by
      change π ∈ RingHom.ker (algebraMap A k)
      rw [hk, hπ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap k (AlgebraicClosure k) (algebraMap A k π) = 0
    rw [hp, map_zero]
  rw [hb, map_mul, x.reduction.commutes, hz, zero_mul]

variable {P : Type u} [CommRing P] [Algebra A P]

include hπ hk in
/-- The density step in a genuine presentation: an equation equal to πg modulo
the square of the center ideal forces g to vanish on the center. -/
theorem Dilatation.presentation_divided_relation (f : P →ₐ[A] R) {g h : P}
    (hh : h ∈ (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)).comap
        f.toRingHom ^ 2)
    (he : algebraMap A P π * g + h ∈ RingHom.ker f.toRingHom) :
    g ∈ (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)).comap f.toRingHom := by
  apply Dilatation.divided_square_mem R k π hπ hk
  have hm := Ideal.mem_map_of_mem f.toRingHom hh
  rw [Ideal.map_pow] at hm
  have hn := (pow_le_pow_left' (Ideal.map_comap_le) 2) hm
  have heq : algebraMap A R π * f g = -f h := by
    have heq : algebraMap A R π * f g + f h = 0 := by
      change f (algebraMap A P π * g + h) = 0 at he
      simpa only [map_add, map_mul, f.commutes] using he
    exact eq_neg_of_add_eq_zero_left heq
  change algebraMap A R π * f g ∈ _
  rw [heq]
  exact neg_mem hn

include hπ hk in
/-- Equations with a π-linear term and a quadratic center term vanish
to second order. The presentation map need not be injective or surjective. -/
theorem Dilatation.presentation_relation_mem_square (f : P →ₐ[A] R) {g h : P}
    (hh : h ∈ (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)).comap
        f.toRingHom ^ 2)
    (he : algebraMap A P π * g + h ∈ RingHom.ker f.toRingHom) :
    algebraMap A P π * g + h ∈
      (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)).comap f.toRingHom ^ 2 := by
  let J := (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)).comap f.toRingHom
  have hg : g ∈ J := Dilatation.presentation_divided_relation R k π hπ hk f hh he
  have hp : algebraMap A P π ∈ J := by
    change f (algebraMap A P π) ∈ Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)
    rw [f.commutes, Dilatation.mem_integralIdeal_iff]
    intro x
    rw [(coordinates R x.point).commutes, x.reduction.commutes]
    have hz : algebraMap A k π = 0 := by
      change π ∈ RingHom.ker (algebraMap A k)
      rw [hk, hπ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap k (AlgebraicClosure k) (algebraMap A k π) = 0
    rw [hz, map_zero]
  exact Ideal.add_mem _ (by simpa only [pow_two] using Ideal.mul_mem_mul hp hg) hh

end AffineEtaleReduction
end LocalDensityMass


namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Same stages reflect divided square relations through their lifts. -/
theorem geometricDilatationStage_dividedSquare_mem
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let J := Dilatation.integralIdeal (A := A) G.carrier κ (AlgebraicClosure κ)
    ∀ g : G.carrier, algebraMap A G.carrier D.uniformizer * g ∈ J ^ 2 → g ∈ J := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  dsimp only
  intro g hg
  exact Dilatation.divided_square_mem (L.geometricDilatationStage D m).carrier κ
    D.uniformizer D.uniformizer_irreducible (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) hg

/-- Source presentations derive the second-order density step at every stage. -/
theorem geometricDilatationStage_presentationSquare
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (P : Type u) [CommRing P] [Algebra A P] :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    ∀ (f : P →ₐ[A] G.carrier) (g h : P),
      let J := (Dilatation.integralIdeal (A := A) G.carrier κ (AlgebraicClosure κ)).comap f.toRingHom
      h ∈ J ^ 2 → algebraMap A P D.uniformizer * g + h ∈ RingHom.ker f.toRingHom →
        g ∈ J ∧ algebraMap A P D.uniformizer * g + h ∈ J ^ 2 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  dsimp only
  intro f g h hh he
  exact ⟨Dilatation.presentation_divided_relation (L.geometricDilatationStage D m).carrier κ
      D.uniformizer D.uniformizer_irreducible (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) f hh he,
    Dilatation.presentation_relation_mem_square (L.geometricDilatationStage D m).carrier κ
      D.uniformizer D.uniformizer_irreducible (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) f hh he⟩

end LocalDensityMass.BasedLattice
