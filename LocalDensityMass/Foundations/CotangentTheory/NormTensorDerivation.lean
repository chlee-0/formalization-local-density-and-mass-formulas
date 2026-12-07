import LocalDensityMass.Foundations.CotangentTheory.GenericLocalDerivation
import LocalDensityMass.Lattice.UnramifiedLatticeBaseChange

/-! The source derivation preserves the tensor image of each integral submodule. This uses neither a receiving basis nor scalar-range equality. -/
noncomputable section
open TensorProduct IsLocalRing
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
section TensorImage
variable {A F R : Type*} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing R] [Algebra A R] {n : ℕ} (L : BasedLattice A F n)

/-- Differentiate only the receiving coefficient in the tensor image. -/
theorem scalarSubmoduleMap_derivation_mem (δ : Derivation A R R)
    (M : Submodule A (Fin n → A)) (x : Fin n → R)
    (hx : x ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) M)) :
    (fun i => δ (x i)) ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) M) := by
  obtain ⟨t, rfl⟩ := hx
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    ext i
    simp
  | tmul r v =>
    refine ⟨δ r ⊗ₜ[A] v, ?_⟩
    ext i
    simp only [scalarSubmoduleMap_tmul]
    simpa only [Algebra.smul_def] using (δ.map_smul (v.val i) r).symm
  | add a b ha hb =>
    have he :
        (fun i => δ ((L.scalarSubmoduleMap (O := R) M) (a + b) i)) =
          ((fun i => δ ((L.scalarSubmoduleMap (O := R) M) a i)) +
            (fun i => δ ((L.scalarSubmoduleMap (O := R) M) b i))) := by
      funext i
      simp only [map_add, Pi.add_apply]
    rw [he]
    exact (LinearMap.range (L.scalarSubmoduleMap (O := R) M)).add_mem ha hb

end TensorImage

section ActualPrime
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (ell : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A)
attribute [local instance] specialPrime_prime

/-- At the prime, the source derivation preserves the tensor
image of B_i. Equality with the receiving norm lattice is separate. -/
theorem specialTangentDerivation_normTensor_mem (i : ℕ)
    (x : Fin n → Localization.AtPrime (L.specialPrime D m q))
    (hx : x ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Localization.AtPrime (L.specialPrime D m q))
        (L.normLattice D.uniformizer i))) :
    (fun j => L.specialTangentDerivation D m q ell (x j)) ∈
      LinearMap.range
        (L.scalarSubmoduleMap (O := Localization.AtPrime (L.specialPrime D m q))
          (L.normLattice D.uniformizer i)) :=
  L.scalarSubmoduleMap_derivation_mem (L.specialTangentDerivation D m q ell)
    (L.normLattice D.uniformizer i) x hx
end ActualPrime
end LocalDensityMass.BasedLattice
