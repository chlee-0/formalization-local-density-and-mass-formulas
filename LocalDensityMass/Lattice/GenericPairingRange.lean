import LocalDensityMass.Foundations.LocalFields.GenericLocalDVR
import LocalDensityMass.Lattice.UnramifiedLatticeBaseChange
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Flat base change of the source pairing conditions. The equation
kernel uses Gram coefficients and an auxiliary divisibility witness.
No receiving basis or equality certificate is supplied. -/
noncomputable section
open TensorProduct IsLocalRing
namespace LocalDensityMass.BasedLattice
section PairingKernel
variable {A F : Type*} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n)

private theorem pairing_mem_iff_single (π : A) (i : ℕ) (x : Fin n → A) :
    x ∈ L.pairingLattice π i ↔ ∀ j, π ^ i ∣ L.h x (Pi.single j 1) := by
  constructor
  · exact fun hx j => hx (Pi.single j 1)
  · intro hx y
    have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : A) := by
      ext j
      simp [Pi.single_apply, mul_ite]
    rw [hy, map_sum]
    exact Finset.dvd_sum (fun j _ => by
      simpa only [map_smul, smul_eq_mul] using dvd_mul_of_dvd_right (hx j) (y j))

private def pairingColumnMap : (Fin n → A) →ₗ[A] (Fin n → A) :=
  LinearMap.pi (fun j => L.h.flip (Pi.single j 1))

private def pairingEquationMap (π : A) (i : ℕ) :
    ((Fin n → A) × (Fin n → A)) →ₗ[A] (Fin n → A) :=
  (L.pairingColumnMap).comp (LinearMap.fst A _ _) -
    (π ^ i) • LinearMap.snd A _ _

private def pairingKernelProjection (π : A) (i : ℕ) :
    LinearMap.ker (L.pairingEquationMap π i) →ₗ[A] L.pairingLattice π i where
  toFun p := ⟨p.val.1, (L.pairing_mem_iff_single π i p.val.1).mpr (by
    intro j
    refine ⟨p.val.2 j, ?_⟩
    have hp := congrFun p.property j
    change L.h p.val.1 (Pi.single j 1) - π ^ i * p.val.2 j = 0 at hp
    exact sub_eq_zero.mp hp)⟩
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; rfl

variable {R E : Type*} [CommRing R] [IsDomain R] [Algebra A R]
  [Field E] [Algebra R E] [IsFractionRing R E]

private def pairingTensorCoordinates :
    R ⊗[A] ((Fin n → A) × (Fin n → A)) ≃ₗ[R]
      ((Fin n → R) × (Fin n → R)) :=
  (TensorProduct.prodRight A R R (Fin n → A) (Fin n → A)).trans
    ((L.scalarCoordinates (O := R)).prodCongr (L.scalarCoordinates (O := R)))


private theorem receiving_h_single_tmul (hinj : Function.Injective (algebraMap A R))
    (r : R) (x : Fin n → A) (j : Fin n) :
    (L.receivingLattice (E := E) hinj).h (L.scalarCoordinates (r ⊗ₜ[A] x))
      (Pi.single j 1) = r * algebraMap A R (L.h x (Pi.single j 1)) := by
  have hx : L.scalarCoordinates (r ⊗ₜ[A] x) =
      r • (fun k => algebraMap A R (x k)) := by
    ext k
    simp [scalarCoordinates_tmul, Algebra.smul_def, mul_comm]
  have he : (fun k : Fin n => algebraMap A R ((Pi.single j (1 : A) : Fin n → A) k)) =
      (Pi.single j (1 : R) : Fin n → R) := by
    ext k
    simp [Pi.single_apply]
  rw [hx, map_smul, LinearMap.smul_apply, smul_eq_mul, ← he,
    L.receivingLattice_h_map (E := E) hinj]

private theorem pairing_tensor_equation (hinj : Function.Injective (algebraMap A R))
    (π : A) (i : ℕ) (w : R ⊗[A] ((Fin n → A) × (Fin n → A))) (j : Fin n) :
    L.scalarCoordinates (AlgebraTensorModule.lTensor R R (L.pairingEquationMap π i) w) j =
      (L.receivingLattice (E := E) hinj).h (L.pairingTensorCoordinates w).1 (Pi.single j 1) -
        algebraMap A R π ^ i * (L.pairingTensorCoordinates w).2 j := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
    rw [ha, hb]
    ring
  | tmul r p =>
    rcases p with ⟨x, y⟩
    simp only [AlgebraTensorModule.lTensor_tmul, pairingTensorCoordinates,
      LinearEquiv.trans_apply, TensorProduct.prodRight_tmul, LinearEquiv.prodCongr_apply]
    rw [L.receiving_h_single_tmul (E := E) hinj r x j]
    simp only [scalarCoordinates_tmul]
    change algebraMap A R (L.h x (Pi.single j 1) - π ^ i * y j) * r =
      r * algebraMap A R (L.h x (Pi.single j 1)) -
        algebraMap A R π ^ i * (algebraMap A R (y j) * r)
    simp only [map_sub, map_mul, map_pow]
    ring

private theorem pairing_projection_tensor_coordinates (π : A) (i : ℕ)
    (z : R ⊗[A] LinearMap.ker (L.pairingEquationMap π i)) (j : Fin n) :
    L.scalarSubmoduleMap (L.pairingLattice π i)
        ((L.pairingKernelProjection π i).baseChange R z) j =
      (L.pairingTensorCoordinates
        (AlgebraTensorModule.lTensor R R (LinearMap.ker (L.pairingEquationMap π i)).subtype z)).1 j := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, Prod.fst_add, ha, hb]
  | tmul r p => rfl

/-- Flat base change of the pairing conditions, with the tensor
image and mapped Gram. No receiving basis or kernel equality is assumed. -/
theorem receivingLattice_pairing_range_of_flat [Module.Flat A R]
    (hinj : Function.Injective (algebraMap A R)) (π : A) (i : ℕ) :
    LinearMap.range (L.scalarSubmoduleMap (O := R) (L.pairingLattice π i)) =
      (L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A R π) i := by
  classical
  apply le_antisymm
  · rintro x ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
    | tmul r v =>
      have h := ((L.receivingLattice (E := E) hinj).pairingLattice
        (algebraMap A R π) i).smul_mem r (L.receivingLattice_pairing_map_mem (E := E) hinj π i v)
      change (fun k => r * algebraMap A R (v.val k)) ∈
        (L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A R π) i at h
      simpa only [scalarSubmoduleMap_tmul, mul_comm] using h
  · intro x hx
    have hb := ((L.receivingLattice (E := E) hinj).pairing_mem_iff_single
      (algebraMap A R π) i x).mp hx
    choose y hy using hb
    let w : R ⊗[A] ((Fin n → A) × (Fin n → A)) :=
      (L.pairingTensorCoordinates).symm (x, y)
    have hxy : L.pairingTensorCoordinates w = (x, y) :=
      (L.pairingTensorCoordinates).apply_symm_apply (x, y)
    have hw : AlgebraTensorModule.lTensor R R (L.pairingEquationMap π i) w = 0 := by
      apply (L.scalarCoordinates (O := R)).injective
      rw [map_zero]
      ext j
      rw [L.pairing_tensor_equation (E := E) hinj π i w j, hxy]
      exact sub_eq_zero.mpr (hy j)
    have hk : w ∈ LinearMap.ker
        (AlgebraTensorModule.lTensor R R (L.pairingEquationMap π i)) := hw
    rw [Module.Flat.ker_lTensor_eq R R (L.pairingEquationMap π i)] at hk
    obtain ⟨z, hz⟩ := hk
    refine ⟨(L.pairingKernelProjection π i).baseChange R z, ?_⟩
    ext j
    rw [L.pairing_projection_tensor_coordinates π i z j, hz, hxy]
end PairingKernel

section ActualPrime
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime

/-- The same generic-stalk scalar lattice is constructed from the mapped Gram and faithful-flat injectivity. No receiving model is supplied. -/
def specialLattice :
    let R := Localization.AtPrime (L.specialPrime D m q)
    letI : IsDomain R := L.specialPrime_domain D m q hq hm
    BasedLattice R (FractionRing R) n := by
  let R := Localization.AtPrime (L.specialPrime D m q)
  letI : IsDomain R := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A R := (L.specialPrime_faithfullyFlat D m q).2
  exact L.receivingLattice (E := FractionRing R) (FaithfulSMul.algebraMap_injective A R)

/-- Every Gram coefficient is retained at the same source prime. -/
theorem specialLattice_gram :
    let R := Localization.AtPrime (L.specialPrime D m q)
    letI : IsDomain R := L.specialPrime_domain D m q hq hm
    (L.specialLattice D m hm q hq).gram = L.gram.map (algebraMap A R) := by
  rfl

/-- The pairing lattice base changes to its tensor range at the
same generic prime. Flatness and the receiving scalar model are derived internally. -/
theorem specialPrime_pairingRange (i : ℕ) :
    let R := Localization.AtPrime (L.specialPrime D m q)
    letI : IsDomain R := L.specialPrime_domain D m q hq hm
    LinearMap.range (L.scalarSubmoduleMap (O := R) (L.pairingLattice D.uniformizer i)) =
      (L.specialLattice D m hm q hq).pairingLattice (algebraMap A R D.uniformizer) i := by
  let R := Localization.AtPrime (L.specialPrime D m q)
  letI : IsDomain R := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A R := (L.specialPrime_faithfullyFlat D m q).2
  exact L.receivingLattice_pairing_range_of_flat (E := FractionRing R)
    (FaithfulSMul.algebraMap_injective A R) D.uniformizer i
end ActualPrime
end LocalDensityMass.BasedLattice
