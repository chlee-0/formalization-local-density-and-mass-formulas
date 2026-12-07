import LocalDensityMass.Geometry.Smoothening.SmoothResidueEvaluationBasic

/-! Receiving scalar restriction and whole naturality of the smooth-point residue evaluation. No carrier producer is invoked. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass
namespace DyadicBase
variable {A κ T U V : Type u} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
  [CommRing V] [Algebra κ V]
variable (D : DyadicBase A κ)

/-- The receiving kappa map over the same composite A-actions. -/
def residueReceivingMap (f : T →ₐ[κ] U) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    T →ₐ[A] U := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact f.restrictScalars A

/-- Scalar restriction retains the entire underlying receiving map. -/
theorem residueReceivingMap_apply (f : T →ₐ[κ] U) (x : T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    D.residueReceivingMap f x = f x := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

/-- The receiving identity is the same A-algebra identity. -/
theorem residueReceivingMap_id :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    D.residueReceivingMap (AlgHom.id κ T) = AlgHom.id A T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply AlgHom.ext
  intro x
  rfl

/-- Receiving composition agrees as entire A-algebra maps. -/
theorem residueReceivingMap_comp (f : T →ₐ[κ] U) (g : U →ₐ[κ] V) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A V := ((algebraMap κ V).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ V := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    D.residueReceivingMap (g.comp f) =
      (D.residueReceivingMap g).comp (D.residueReceivingMap f) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A V := ((algebraMap κ V).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ V := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply AlgHom.ext
  intro x
  rfl

end DyadicBase

namespace BasedLattice
variable {A F κ S T U V : Type u} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
  [CommRing V] [Algebra κ V]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
variable (ρ : letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  S →ₐ[A] T) (p : NaiveOrthogonal.Point L.gram S)

/-- Whole residue evaluation is natural under every receiving kappa map. -/
theorem smoothResidueEvaluation_natural (f : T →ₐ[κ] U) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    f.comp (L.smoothResidueEvaluation D m ρ p) =
      L.smoothResidueEvaluation D m ((D.residueReceivingMap f).comp ρ) p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    change f (L.smoothResidueEvaluation D m ρ p (a ⊗ₜ[A] r)) =
      L.smoothResidueEvaluation D m ((D.residueReceivingMap f).comp ρ) p (a ⊗ₜ[A] r)
    rw [L.smoothResidueEvaluation_tmul D m ρ p,
      L.smoothResidueEvaluation_tmul D m ((D.residueReceivingMap f).comp ρ) p,
      map_mul, f.commutes]
    rfl

/-- The receiving identity leaves the same whole evaluation. -/
theorem smoothResidueEvaluation_natural_id :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ((D.residueReceivingMap (AlgHom.id κ T)).comp ρ) p =
      L.smoothResidueEvaluation D m ρ p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  rw [D.residueReceivingMap_id, AlgHom.id_comp]

/-- Two arbitrary receiving maps retain the entire evaluation square. -/
theorem smoothResidueEvaluation_natural_comp (f : T →ₐ[κ] U) (g : U →ₐ[κ] V) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A V := ((algebraMap κ V).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ V := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    g.comp (f.comp (L.smoothResidueEvaluation D m ρ p)) =
      L.smoothResidueEvaluation D m
        (((D.residueReceivingMap g).comp (D.residueReceivingMap f)).comp ρ) p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A V := ((algebraMap κ V).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ V := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  calc
    g.comp (f.comp (L.smoothResidueEvaluation D m ρ p)) =
        (g.comp f).comp (L.smoothResidueEvaluation D m ρ p) := rfl
    _ = L.smoothResidueEvaluation D m ((D.residueReceivingMap (g.comp f)).comp ρ) p :=
      L.smoothResidueEvaluation_natural D m ρ p (g.comp f)
    _ = _ := by rw [D.residueReceivingMap_comp]

/-- Receiving naturality retains both complete universal matrix arrays. -/
theorem smoothResidueEvaluation_natural_pointArrays (f : T →ₐ[κ] U) (j k : Fin n) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    (f.comp (L.smoothResidueEvaluation D m ρ p))
        (1 ⊗ₜ[A] (L.universalPoint D m).matrix j k) = f (ρ (p.matrix j k)) ∧
      (f.comp (L.smoothResidueEvaluation D m ρ p))
        (1 ⊗ₜ[A] (L.universalPoint D m).inverse j k) = f (ρ (p.inverse j k)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  have h := L.smoothResidueEvaluation_pointArrays D m ρ p j k
  constructor
  · change f (L.smoothResidueEvaluation D m ρ p
      (1 ⊗ₜ[A] (L.universalPoint D m).matrix j k)) = f (ρ (p.matrix j k))
    exact congrArg f h.1
  · change f (L.smoothResidueEvaluation D m ρ p
      (1 ⊗ₜ[A] (L.universalPoint D m).inverse j k)) = f (ρ (p.inverse j k))
    exact congrArg f h.2

section IntegralSource
variable {S' : Type u} [CommRing S'] [Algebra A S'] [Algebra.Smooth A S']
variable (α : S →ₐ[A] S')
variable (ρ' : letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  S' →ₐ[A] T)

/-- The whole residue evaluation respects integral scalar maps. -/
theorem smoothResidueEvaluation_integral_natural :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ρ' (NaiveOrthogonal.Point.mapHom L.gram α p) =
      L.smoothResidueEvaluation D m (ρ'.comp α) p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    rw [L.smoothResidueEvaluation_tmul D m ρ' (NaiveOrthogonal.Point.mapHom L.gram α p),
      L.smoothResidueEvaluation_tmul D m (ρ'.comp α) p]
    have hr := DFunLike.congr_fun (L.isometryAlgebraMap_natural D m α p) r
    change α (L.isometryAlgebraMap D m S p r) =
      L.isometryAlgebraMap D m S' (NaiveOrthogonal.Point.mapHom L.gram α p) r at hr
    rw [← hr]
    rfl

/-- Integral source naturality retains both universal matrix arrays. -/
theorem smoothResidueEvaluation_integral_pointArrays (j k : Fin n) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ρ' (NaiveOrthogonal.Point.mapHom L.gram α p)
        (1 ⊗ₜ[A] (L.universalPoint D m).matrix j k) = ρ' (α (p.matrix j k)) ∧
      L.smoothResidueEvaluation D m ρ' (NaiveOrthogonal.Point.mapHom L.gram α p)
        (1 ⊗ₜ[A] (L.universalPoint D m).inverse j k) = ρ' (α (p.inverse j k)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  have h := L.smoothResidueEvaluation_pointArrays D m ρ'
    (NaiveOrthogonal.Point.mapHom L.gram α p) j k
  exact h

/-- Integral and receiving scalar maps retain the entire same evaluation square. -/
theorem smoothResidueEvaluation_integral_receiving_natural (f : T →ₐ[κ] U) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    f.comp (L.smoothResidueEvaluation D m ρ' (NaiveOrthogonal.Point.mapHom L.gram α p)) =
      L.smoothResidueEvaluation D m (((D.residueReceivingMap f).comp ρ').comp α) p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A U := ((algebraMap κ U).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [L.smoothResidueEvaluation_integral_natural D m p α ρ']
  exact L.smoothResidueEvaluation_natural D m (ρ'.comp α) p f

end IntegralSource

end BasedLattice
end LocalDensityMass
