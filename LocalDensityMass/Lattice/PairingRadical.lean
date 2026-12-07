import LocalDensityMass.Lattice.JordanRanks
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! The source X_i is the radical lattice of the normalized pairing.
This is a bilinear construction on A_i, separate from the quadratic radical
on B_i. Division is performed integrally before reduction. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] [Field κ] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ)

/-- The unique integral value h(x,y)/π^i on A_i. -/
def integralPairingValue (x y : L.pairingLattice π i) : A :=
  Classical.choose (x.property y.val)

theorem integralPairingValue_spec (x y : L.pairingLattice π i) :
    π^i * L.integralPairingValue π i x y = L.h x y :=
  (Classical.choose_spec (x.property y.val)).symm

/-- The pairing divided by π^i as an integral bilinear form. -/
def integralPairing (hπ : π ≠ 0) : LinearMap.BilinForm A (L.pairingLattice π i) := by
  let f := L.integralPairingValue π i
  have hadd : ∀ x z y, f (x+z) y = f x y + f z y := by
    intro x z y
    apply mul_left_cancel₀ (pow_ne_zero i hπ)
    simp only [mul_add, integralPairingValue_spec, f]
    simp
  have hsmul : ∀ a x y, f (a • x) y = a * f x y := by
    intro a x y
    apply mul_left_cancel₀ (pow_ne_zero i hπ)
    change π^i * L.integralPairingValue π i (a • x) y = π^i * (a * f x y)
    rw [mul_left_comm, integralPairingValue_spec, integralPairingValue_spec]
    simp
  have hsym : ∀ x y, f x y = f y x := by
    intro x y
    apply mul_left_cancel₀ (pow_ne_zero i hπ)
    simp only [f, integralPairingValue_spec]
    exact L.h_symmetric.eq x y
  refine { toFun := fun x => { toFun := f x, map_add' := ?_, map_smul' := ?_ },
           map_add' := ?_, map_smul' := ?_ }
  · intro y z; rw [hsym, hadd, hsym y, hsym z]
  · intro a y; rw [hsym, hsmul, hsym y]; rfl
  · intro x z; ext y; exact hadd x z y
  · intro a x; ext y; exact hsmul a x y

@[simp] theorem integralPairing_apply (hπ : π ≠ 0) (x y : L.pairingLattice π i) :
    L.integralPairing π i hπ x y = L.integralPairingValue π i x y := rfl

theorem integralPairing_symmetric (hπ : π ≠ 0) :
    (L.integralPairing π i hπ).IsSymm := by
  refine ⟨?_⟩
  intro x y
  apply mul_left_cancel₀ (pow_ne_zero i hπ)
  simp only [integralPairing_apply, integralPairingValue_spec]
  exact L.h_symmetric.eq x y

/-- X_i as a submodule of the integral lattice. -/
def pairingRadicalLattice : Submodule A (Fin n → A) where
  carrier := {x | x ∈ L.pairingLattice π i ∧
    ∀ y ∈ L.pairingLattice π i, π^(i+1) ∣ L.h x y}
  zero_mem' := ⟨(L.pairingLattice π i).zero_mem, by simp⟩
  add_mem' := by
    rintro x z ⟨hx,hx'⟩ ⟨hz,hz'⟩
    refine ⟨(L.pairingLattice π i).add_mem hx hz, ?_⟩
    intro y hy; simpa using dvd_add (hx' y hy) (hz' y hy)
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    refine ⟨(L.pairingLattice π i).smul_mem a hx, ?_⟩
    intro y hy; simpa using (hx' y hy).mul_left a

theorem pairingRadicalLattice_le : L.pairingRadicalLattice π i ≤ L.pairingLattice π i :=
  fun _ hx => hx.1

theorem jordanLayerAmbient_le_pairingRadicalLattice :
    L.jordanLayerAmbient π i ≤ L.pairingRadicalLattice π i := by
  intro x hx
  refine ⟨L.jordanLayerAmbient_le π i hx, ?_⟩
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,hu,rfl⟩ := hw
  intro y hy
  change π^(i+1) ∣ L.h (z + π • u) y
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply dvd_add (hz y)
  rw [L.h_symmetric.eq u y, pow_succ']
  exact mul_dvd_mul_left π (hy u)

namespace FiniteModularAssembly
variable {L π i} (J : L.FiniteModularAssembly π) (hπ : π ≠ 0)
variable (ρ : A →+* κ) (hker : RingHom.ker ρ = Ideal.span {π})

include J hπ hker in
/-- The coordinate radical condition has exactly the intrinsic filtration kernel. -/
theorem pairingRadicalLattice_eq (i : ℕ) :
    L.pairingRadicalLattice π i = L.jordanLayerAmbient π i := by
  letI := Module.compHom κ ρ
  apply le_antisymm _ (L.jordanLayerAmbient_le_pairingRadicalLattice π i)
  intro x hx
  let v : L.pairingLattice π i := ⟨x,hx.1⟩
  have hv : v ∈ LinearMap.ker (J.layerReduction ρ i) := by
    ext j k
    change ρ ((J.decomposition.assembly.symm x) j.val k) = 0
    have hp : (J.decomposition.assembly.symm x) j.val ∈
        (J.decomposition.block j.val).pairingLattice π (i+1) := by
      intro y
      have hy : J.decomposition.embedding j.val y ∈ L.pairingLattice π i :=
        J.decomposition.embedding_pairingLattice_mem π i j.val y
          (((J.modular j.val).presentation hπ).pairingLattice_mem hπ i y |>.mpr
            ⟨y, by simp [j.property]⟩)
      have h := hx.2 _ hy
      rw [← J.decomposition.assembly.apply_symm_apply x,
        J.decomposition.pairing_component] at h
      exact h
    obtain ⟨u,hu⟩ := ((J.modular j.val).presentation hπ).pairingLattice_mem hπ _ _ |>.mp hp
    rw [hu, j.property]
    simp [reduction_pi (π := π) ρ hker]
  rw [J.layerReduction_ker ρ hker hπ i] at hv
  exact hv

include J hπ hker in
/-- Orthogonal block formula: replace precisely the scale-i blocks
by π times those blocks, retaining the embedded pairing. -/
theorem pairingRadicalLattice_jordan (i : ℕ) :
    L.pairingRadicalLattice π i = ⨆ j : J.index,
      L.scalarLattice (J.decomposition.blockRange j)
        (π^(if J.scale j = i then 1 else i-J.scale j)) := by
  letI := Module.compHom κ ρ
  apply le_antisymm
  · intro x hx
    let v : L.pairingLattice π i := ⟨x,hx.1⟩
    have hv : v ∈ LinearMap.ker (J.layerReduction ρ i) := by
      rw [J.layerReduction_ker ρ hker hπ i]
      change x ∈ L.jordanLayerAmbient π i
      rw [← J.pairingRadicalLattice_eq hπ ρ hker i]
      exact hx
    rw [← J.decomposition.assembly.apply_symm_apply x, J.decomposition.assembly_sum]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.mem_iSup_of_mem j
    by_cases hj : J.scale j = i
    · have hz : ∀ k, π ∣ (J.decomposition.assembly.symm x) j k := by
        intro k
        apply (reduction_zero_iff (π := π) ρ hker _).mp
        exact congrFun (congrFun hv ⟨j,hj⟩) k
      choose u hu using hz
      refine ⟨J.decomposition.embedding j u, ⟨u,rfl⟩, ?_⟩
      simp only [hj, if_true, pow_one, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← map_smul]
      congr 1
      funext k
      exact (hu k).symm
    · obtain ⟨u,hu⟩ := J.coordinates_pairing hπ i v j
      refine ⟨J.decomposition.embedding j u, ⟨u,rfl⟩, ?_⟩
      simp only [hj, if_false, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← map_smul, hu]
  · apply iSup_le
    intro j
    rintro x ⟨y,⟨u,rfl⟩,rfl⟩
    change π^(if J.scale j = i then 1 else i-J.scale j) •
      J.decomposition.embedding j u ∈ L.pairingRadicalLattice π i
    rw [J.pairingRadicalLattice_eq hπ ρ hker i]
    by_cases hj : J.scale j = i
    · simp only [hj, if_true, pow_one]
      exact L.pi_mem_jordanLayerDenominator π i
        ⟨J.decomposition.embedding j u,
          J.decomposition.embedding_pairingLattice_mem π i j u
            (((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr
              ⟨u, by simp [hj]⟩)⟩
    · simp only [hj, if_false]
      by_cases hs : i < J.scale j
      · apply (le_sup_left : L.pairingLattice π (i+1) ≤ L.jordanLayerAmbient π i)
        rw [Nat.sub_eq_zero_of_le (by omega : i ≤ J.scale j), pow_zero, one_smul]
        apply J.decomposition.embedding_pairingLattice_mem π (i+1) j u
        exact ((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr
          ⟨u, by simp [Nat.sub_eq_zero_of_le (by omega : i+1 ≤ J.scale j)]⟩
      · apply (le_sup_right : L.scalarLattice (L.pairingLattice π (i-1)) π ≤ L.jordanLayerAmbient π i)
        have hp : i-J.scale j = 1+((i-1)-J.scale j) := by omega
        rw [hp, pow_add, pow_one, mul_smul]
        refine ⟨π^((i-1)-J.scale j) • J.decomposition.embedding j u, ?_, rfl⟩
        rw [← map_smul]
        apply J.decomposition.embedding_pairingLattice_mem
        exact ((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr ⟨u,rfl⟩

end FiniteModularAssembly

variable (ρ : A →+* κ) (hker : RingHom.ker ρ = Ideal.span {π})

/-- Reduction of the integral normalized pairing, initially A-linear. -/
def reducedPairingA (hπ : π ≠ 0) :
    letI := Module.compHom κ ρ;
    (L.pairingLattice π i) →ₗ[A] (L.pairingLattice π i) →ₗ[A] κ := by
  letI := Module.compHom κ ρ
  exact (L.integralPairing π i hπ).compr₂ (Module.compHom.toLinearMap ρ)

@[simp] theorem reducedPairingA_apply (hπ : π ≠ 0) (x y : L.pairingLattice π i) :
    L.reducedPairingA π i ρ hπ x y = ρ (L.integralPairingValue π i x y) := rfl

include hker in
/-- The reduced normalized value is zero precisely at one more pairing power. -/
theorem reducedPairingA_eq_zero (hπ : π ≠ 0) (x y : L.pairingLattice π i) :
    L.reducedPairingA π i ρ hπ x y = 0 ↔ π^(i+1) ∣ L.h x y := by
  rw [reducedPairingA_apply, FiniteModularAssembly.reduction_zero_iff (π := π) ρ hker,
    ← L.integralPairingValue_spec π i x y, pow_succ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero i hπ)).symm

include hker in
/-- Its radical preimage is the source X_i, with no nondegeneracy input. -/
theorem reducedPairingA_ker (hπ : π ≠ 0) :
    letI := Module.compHom κ ρ;
    LinearMap.ker (L.reducedPairingA π i ρ hπ) =
      (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype := by
  letI := Module.compHom κ ρ
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · intro hx
    exact ⟨x.property, fun y hy => (L.reducedPairingA_eq_zero π i ρ hker hπ x ⟨y,hy⟩).mp (hx _)⟩
  · intro hx y
    exact (L.reducedPairingA_eq_zero π i ρ hker hπ x y).mpr (hx.2 y y.property)

/-- πA_i, used for the source prequotient A_i/πA_i. -/
def pairingPiMultiple : Submodule A (L.pairingLattice π i) :=
  LinearMap.range (π • LinearMap.id)

theorem pairingPiMultiple_le_X : L.pairingPiMultiple π i ≤
    (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype := by
  rintro _ ⟨x,rfl⟩
  exact L.jordanLayerAmbient_le_pairingRadicalLattice π i (L.pi_mem_jordanLayerDenominator π i x)

/-- Any submodule inside X_i permits bilinear quotient descent. -/
def quotientPairingA (hπ : π ≠ 0) (S : Submodule A (L.pairingLattice π i))
    (hS : S ≤ (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype) :
    letI := Module.compHom κ ρ;
    (L.pairingLattice π i) ⧸ S →ₗ[A] (L.pairingLattice π i) ⧸ S →ₗ[A] κ := by
  letI := Module.compHom κ ρ
  have hk := hS.trans (L.reducedPairingA_ker π i ρ hker hπ).symm.le
  apply (L.reducedPairingA π i ρ hπ).liftQ₂ S S hk
  intro x hx
  ext y
  change L.reducedPairingA π i ρ hπ y x = 0
  change ρ ((L.integralPairing π i hπ) y x) = 0
  rw [← (L.integralPairing_symmetric π i hπ).eq x y]
  exact congrArg (fun f => f y) (hk hx)

@[simp] theorem quotientPairingA_mk (hπ : π ≠ 0)
    (S : Submodule A (L.pairingLattice π i))
    (hS : S ≤ (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype)
    (x y : L.pairingLattice π i) :
    L.quotientPairingA π i ρ hker hπ S hS (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      ρ (L.integralPairingValue π i x y) := rfl

include hker in
theorem quotientPairingA_radical_comap (hπ : π ≠ 0)
    (S : Submodule A (L.pairingLattice π i))
    (hS : S ≤ (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype) :
    letI := Module.compHom κ ρ;
    (LinearMap.ker (L.quotientPairingA π i ρ hker hπ S hS)).comap S.mkQ =
      (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype := by
  letI := Module.compHom κ ρ
  rw [← L.reducedPairingA_ker π i ρ hker hπ]
  ext x
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.zero_apply, Submodule.Quotient.forall]
  rfl

variable (hρ : Function.Surjective ρ)

/-- Residue scalars on a pairing quotient killed by π. -/
def pairingQuotientModule (S : Submodule A (L.pairingLattice π i))
    (hSpi : ∀ x : L.pairingLattice π i, π • x ∈ S) :
    Module κ ((L.pairingLattice π i) ⧸ S) :=
  LocalDensityMass.ResidueScalars.module ρ hρ
    (LocalDensityMass.ResidueScalars.quotient_kernel_annihilates ρ π hker S hSpi)

/-- The descended normalized pairing is genuinely bilinear over κ. -/
def quotientPairing (hπ : π ≠ 0) (S : Submodule A (L.pairingLattice π i))
    (hS : S ≤ (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype)
    (hSpi : ∀ x : L.pairingLattice π i, π • x ∈ S) :
    letI := L.pairingQuotientModule π i ρ hker hρ S hSpi;
    LinearMap.BilinForm κ ((L.pairingLattice π i) ⧸ S) := by
  letI := L.pairingQuotientModule π i ρ hker hρ S hSpi
  letI := Module.compHom κ ρ
  let b := L.quotientPairingA π i ρ hker hπ S hS
  have hs : ∀ a : A, ∀ x : (L.pairingLattice π i) ⧸ S, ρ a • x = a • x :=
    fun a x => LocalDensityMass.ResidueScalars.module_map_smul ρ hρ _ a x
  refine { toFun := fun x => { toFun := b x, map_add' := (b x).map_add,
                               map_smul' := ?_ },
           map_add' := ?_, map_smul' := ?_ }
  · intro a y
    obtain ⟨c,rfl⟩ := hρ a
    rw [hs, (b x).map_smul]
    rfl
  · intro x z
    apply LinearMap.ext
    intro y
    change b (x+z) y = b x y + b z y
    exact congrArg (fun f => f y) (b.map_add x z)
  · intro a x
    obtain ⟨c,rfl⟩ := hρ a
    apply LinearMap.ext
    intro y
    change b (ρ c • x) y = ρ c * b x y
    rw [hs, b.map_smul]
    rfl

@[simp] theorem quotientPairing_mk (hπ : π ≠ 0)
    (S : Submodule A (L.pairingLattice π i))
    (hS : S ≤ (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype)
    (hSpi : ∀ x : L.pairingLattice π i, π • x ∈ S) (x y : L.pairingLattice π i) :
    L.quotientPairing π i ρ hker hρ hπ S hS hSpi
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      ρ (L.integralPairingValue π i x y) := rfl

theorem quotientPairing_symmetric (hπ : π ≠ 0)
    (S : Submodule A (L.pairingLattice π i))
    (hS : S ≤ (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype)
    (hSpi : ∀ x : L.pairingLattice π i, π • x ∈ S) :
    letI := L.pairingQuotientModule π i ρ hker hρ S hSpi;
    (L.quotientPairing π i ρ hker hρ hπ S hS hSpi).IsSymm := by
  letI := L.pairingQuotientModule π i ρ hker hρ S hSpi
  refine ⟨?_⟩
  intro x y
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  change ρ ((L.integralPairing π i hπ) x y) = ρ ((L.integralPairing π i hπ) y x)
  rw [(L.integralPairing_symmetric π i hπ).eq x y]

abbrev PairingResidue := (L.pairingLattice π i) ⧸ L.pairingPiMultiple π i

def pairingResidueModule : Module κ (L.PairingResidue π i) :=
  L.pairingQuotientModule π i ρ hker hρ (L.pairingPiMultiple π i) (fun x => ⟨x,rfl⟩)

/-- The source symmetric bilinear form π^(-i)h mod π on A_i/πA_i. -/
def pairingResidueForm (hπ : π ≠ 0) :
    letI := L.pairingResidueModule π i ρ hker hρ;
    LinearMap.BilinForm κ (L.PairingResidue π i) :=
  L.quotientPairing π i ρ hker hρ hπ (L.pairingPiMultiple π i)
    (L.pairingPiMultiple_le_X π i) (fun x => ⟨x,rfl⟩)

include hker in
/-- Exact inverse image of the residue radical. -/
theorem pairingResidueForm_radical_preimage (hπ : π ≠ 0) (x : L.pairingLattice π i) :
    letI := L.pairingResidueModule π i ρ hker hρ;
    (∀ y : L.PairingResidue π i,
      L.pairingResidueForm π i ρ hker hρ hπ (Submodule.Quotient.mk x) y = 0) ↔
      x.val ∈ L.pairingRadicalLattice π i := by
  letI := L.pairingResidueModule π i ρ hker hρ
  rw [Submodule.Quotient.forall]
  constructor
  · intro hx
    exact ⟨x.property, fun y hy =>
      (L.reducedPairingA_eq_zero π i ρ hker hπ x ⟨y,hy⟩).mp (hx _)⟩
  · intro hx y
    exact (L.reducedPairingA_eq_zero π i ρ hker hπ x y).mpr (hx.2 y y.property)

/-- The intrinsic Jordan layer carries the induced normalized pairing. -/
def jordanLayerPairing (hπ : π ≠ 0) :
    letI := L.jordanLayerModule π ρ hρ hker i;
    LinearMap.BilinForm κ (L.JordanLayer π i) :=
  L.quotientPairing π i ρ hker hρ hπ (L.jordanLayerDenominator π i)
    (fun _ hx => L.jordanLayerAmbient_le_pairingRadicalLattice π i hx)
    (L.pi_mem_jordanLayerDenominator π i)

/-- The source scale bound of X_i follows directly from its pairing definition. -/
theorem pairingRadicalLattice_scaleIdeal_le :
    L.scaleIdeal (L.pairingRadicalLattice π i) ≤ Ideal.span {π^(i+1)} := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact Ideal.mem_span_singleton.mpr (x.property.2 y y.property.1)

theorem pairingRadicalLattice_normIdeal_le :
    L.normIdeal (L.pairingRadicalLattice π i) ≤ Ideal.span {π^(i+1)} :=
  (L.normIdeal_le_scaleIdeal _).trans (L.pairingRadicalLattice_scaleIdeal_le π i)

theorem pairingRadicalLattice_weightIdeal_le :
    L.weightIdeal (L.pairingRadicalLattice π i) π ≤ Ideal.span {π^(i+1)} :=
  (L.weightIdeal_le_normIdeal _ π).trans (L.pairingRadicalLattice_normIdeal_le π i)

abbrev PairingNondegenerateQuotient := (L.pairingLattice π i) ⧸
  (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype

def pairingNondegenerateModule : Module κ (L.PairingNondegenerateQuotient π i) :=
  L.pairingQuotientModule π i ρ hker hρ _
    (fun x => L.pairingPiMultiple_le_X π i ⟨x,rfl⟩)

/-- The quotient A_i/X_i carries the normalized form. -/
def pairingNondegenerateForm (hπ : π ≠ 0) :
    letI := L.pairingNondegenerateModule π i ρ hker hρ;
    LinearMap.BilinForm κ (L.PairingNondegenerateQuotient π i) :=
  L.quotientPairing π i ρ hker hρ hπ _ le_rfl
    (fun x => L.pairingPiMultiple_le_X π i ⟨x,rfl⟩)

theorem pairingNondegenerateForm_nondegenerate (hπ : π ≠ 0) :
    letI := L.pairingNondegenerateModule π i ρ hker hρ;
    (L.pairingNondegenerateForm π i ρ hker hρ hπ).Nondegenerate := by
  letI := L.pairingNondegenerateModule π i ρ hker hρ
  let b := L.pairingNondegenerateForm π i ρ hker hρ hπ
  have hs : ∀ x y, b x y = b y x := by
    intro x y
    exact (L.quotientPairing_symmetric π i ρ hker hρ hπ _ le_rfl _).eq x y
  have hl : b.SeparatingLeft := by
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ x =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨x.property, ?_⟩
    intro y hy
    exact (L.reducedPairingA_eq_zero π i ρ hker hπ x ⟨y,hy⟩).mp
      (hx (Submodule.Quotient.mk ⟨y,hy⟩))
  exact ⟨hl, fun y hy => hl y (fun x => by rw [hs]; exact hy x)⟩

variable [IsDiscreteValuationRing A] [CharZero A] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

/-- Source eq:beta-canonical-radical-lattice, with A_(-1)=A_0=L. -/
theorem canonicalPairingRadicalLattice_eq :
    L.pairingRadicalLattice D.uniformizer i = L.jordanLayerAmbient D.uniformizer i :=
  (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).pairingRadicalLattice_eq
    D.uniformizer_irreducible.ne_zero D.reduction D.reduction_kernel i

/-- The full source block formula uses distinct scales. -/
theorem canonicalPairingRadicalLattice_jordan :
    let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible;
    L.pairingRadicalLattice D.uniformizer i = ⨆ j : J.index,
      L.scalarLattice (J.decomposition.blockRange j)
        (D.uniformizer^(if J.scale j = i then 1 else i-J.scale j)) := by
  exact (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly.pairingRadicalLattice_jordan
    D.uniformizer_irreducible.ne_zero D.reduction D.reduction_kernel i

/-- Both residue pairing spaces are finite-dimensional over κ. -/
theorem pairingResidue_finiteDimensional :
    letI := L.pairingResidueModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective;
    FiniteDimensional κ (L.PairingResidue D.uniformizer i) := by
  haveI : Module.Finite A (L.pairingLattice D.uniformizer i) := inferInstance
  haveI : Module.Finite A (L.PairingResidue D.uniformizer i) := inferInstance
  exact LocalDensityMass.ResidueScalars.finiteModule D.reduction D.reduction_surjective
    (LocalDensityMass.ResidueScalars.quotient_kernel_annihilates D.reduction
      D.uniformizer D.reduction_kernel (L.pairingPiMultiple D.uniformizer i) (fun x => ⟨x,rfl⟩))

theorem pairingNondegenerate_finiteDimensional :
    letI := L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective;
    FiniteDimensional κ (L.PairingNondegenerateQuotient D.uniformizer i) := by
  haveI : Module.Finite A (L.pairingLattice D.uniformizer i) := inferInstance
  haveI : Module.Finite A (L.PairingNondegenerateQuotient D.uniformizer i) := inferInstance
  exact LocalDensityMass.ResidueScalars.finiteModule D.reduction D.reduction_surjective
    (LocalDensityMass.ResidueScalars.quotient_kernel_annihilates D.reduction
      D.uniformizer D.reduction_kernel _ (fun x => L.pairingPiMultiple_le_X D.uniformizer i ⟨x,rfl⟩))

/-- The quotient A_i/X_i is the intrinsic Jordan layer over κ. -/
def canonicalPairingQuotientEquivLayer :
    letI := L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective;
    letI := L.jordanLayerModule D.uniformizer D.reduction D.reduction_surjective D.reduction_kernel i;
    L.PairingNondegenerateQuotient D.uniformizer i ≃ₗ[κ] L.JordanLayer D.uniformizer i := by
  letI := L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective
  letI := L.jordanLayerModule D.uniformizer D.reduction D.reduction_surjective D.reduction_kernel i
  have he : (L.pairingRadicalLattice D.uniformizer i).comap
      (L.pairingLattice D.uniformizer i).subtype = L.jordanLayerDenominator D.uniformizer i := by
    rw [L.canonicalPairingRadicalLattice_eq i D]; rfl
  let e := Submodule.quotEquivOfEq _ _ he
  have hkX := LocalDensityMass.ResidueScalars.quotient_kernel_annihilates D.reduction
    D.uniformizer D.reduction_kernel
    ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype)
    (fun x => L.pairingPiMultiple_le_X D.uniformizer i ⟨x,rfl⟩)
  have hkT := LocalDensityMass.ResidueScalars.quotient_kernel_annihilates D.reduction
    D.uniformizer D.reduction_kernel (L.jordanLayerDenominator D.uniformizer i)
    (L.pi_mem_jordanLayerDenominator D.uniformizer i)
  exact { e.toAddEquiv with
    map_smul' := by
      intro a x
      obtain ⟨c,rfl⟩ := D.reduction_surjective a
      change e (D.reduction c • x) = D.reduction c • e x
      rw [show D.reduction c • x = c • x from
        LocalDensityMass.ResidueScalars.module_map_smul D.reduction D.reduction_surjective hkX c x,
        show D.reduction c • e x = c • e x from
        LocalDensityMass.ResidueScalars.module_map_smul D.reduction D.reduction_surjective hkT c (e x)]
      exact e.map_smul c x }

/-- The dimension of the nondegenerate quotient is the intrinsic source n_i. -/
theorem canonicalPairingQuotient_finrank :
    letI := L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective;
    Module.finrank κ (L.PairingNondegenerateQuotient D.uniformizer i) = L.jordanRank D i := by
  letI := L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective
  letI := L.jordanLayerModule D.uniformizer D.reduction D.reduction_surjective D.reduction_kernel i
  exact (L.canonicalPairingQuotientEquivLayer i D).finrank_eq

/-- Nondegeneracy is proved from the radical lattice identity, rather than
from a quadratic-radical assertion about V_i. Both arguments are separated. -/
theorem canonicalJordanLayerPairing_nondegenerate :
    letI := L.jordanLayerModule D.uniformizer D.reduction D.reduction_surjective D.reduction_kernel i;
    (L.jordanLayerPairing D.uniformizer i D.reduction D.reduction_kernel
      D.reduction_surjective D.uniformizer_irreducible.ne_zero).Nondegenerate := by
  letI := L.jordanLayerModule D.uniformizer D.reduction D.reduction_surjective D.reduction_kernel i
  let b := L.jordanLayerPairing D.uniformizer i D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero
  have hs : ∀ x y, b x y = b y x := by
    intro x y
    exact (L.quotientPairing_symmetric D.uniformizer i D.reduction D.reduction_kernel
      D.reduction_surjective D.uniformizer_irreducible.ne_zero _ _ _).eq x y
  have hl : b.SeparatingLeft := by
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ x =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change x.val ∈ L.jordanLayerAmbient D.uniformizer i
    rw [← L.canonicalPairingRadicalLattice_eq i D]
    refine ⟨x.property, ?_⟩
    intro y hy
    exact (L.reducedPairingA_eq_zero D.uniformizer i D.reduction D.reduction_kernel
      D.uniformizer_irreducible.ne_zero x ⟨y,hy⟩).mp
        (hx (Submodule.Quotient.mk ⟨y,hy⟩))
  exact ⟨hl, fun y hy => hl y (fun x => by rw [hs]; exact hy x)⟩

/-- Residue map induced by B_i⊆A_i, initially A-linear. -/
def normToPairingResidueA : L.PreResidual D i →ₗ[A] L.PairingResidue D.uniformizer i := by
  let e := Submodule.inclusion (L.normLattice_le_pairingLattice D.uniformizer i)
  apply (L.piMultiple D i).mapQ (L.pairingPiMultiple D.uniformizer i) e
  rintro z ⟨x,rfl⟩
  change e (D.uniformizer • x) ∈ L.pairingPiMultiple D.uniformizer i
  rw [e.map_smul]
  exact ⟨e x,rfl⟩

/-- The source pullback map B_i/πB_i→A_i/πA_i is κ-linear. -/
def normToPairingResidue :
    letI := L.preResidualModule D i;
    letI := L.pairingResidueModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective;
    L.PreResidual D i →ₗ[κ] L.PairingResidue D.uniformizer i := by
  letI := L.preResidualModule D i
  letI := L.pairingResidueModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective
  let f := L.normToPairingResidueA i D
  have hkB := LocalDensityMass.ResidueScalars.quotient_kernel_annihilates D.reduction
    D.uniformizer D.reduction_kernel (L.piMultiple D i) (L.pi_smul_mem D i)
  have hkA := LocalDensityMass.ResidueScalars.quotient_kernel_annihilates D.reduction
    D.uniformizer D.reduction_kernel (L.pairingPiMultiple D.uniformizer i) (fun x => ⟨x,rfl⟩)
  refine { toFun := f
           map_add' := f.map_add
           map_smul' := ?_ }
  ·
      intro a x
      obtain ⟨c,rfl⟩ := D.reduction_surjective a
      change f (D.reduction c • x) = D.reduction c • f x
      rw [show D.reduction c • x = c • x from
        LocalDensityMass.ResidueScalars.module_map_smul D.reduction D.reduction_surjective hkB c x,
        show D.reduction c • f x = c • f x from
        LocalDensityMass.ResidueScalars.module_map_smul D.reduction D.reduction_surjective hkA c (f x)]
      exact f.map_smul c x

@[simp] theorem normToPairingResidue_mk (x : L.normLattice D.uniformizer i) :
    L.normToPairingResidue i D (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x.val,x.property.1⟩ : L.pairingLattice D.uniformizer i) := rfl

/-- The pullback is exactly the already constructed residual polar Λbar_i.
This does not assert its nondegeneracy on B_i/πB_i or on V_i. -/
theorem preResidualPairing_pullback :
    letI := L.preResidualModule D i;
    letI := L.pairingResidueModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective;
    ∀ x y : L.PreResidual D i,
      L.pairingResidueForm D.uniformizer i D.reduction D.reduction_kernel
        D.reduction_surjective D.uniformizer_irreducible.ne_zero
        (L.normToPairingResidue i D x) (L.normToPairingResidue i D y) =
      QuadraticMap.polar (L.preResidualQuadratic D i) x y := by
  letI := L.preResidualModule D i
  letI := L.pairingResidueModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective
  intro x y
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  rw [L.preResidualQuadratic_polar_mk D i x y]
  change D.reduction (L.integralPairingValue D.uniformizer i ⟨x.val,x.property.1⟩
    ⟨y.val,y.property.1⟩) = _
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
  rw [L.integralPairingValue_spec,
    L.integralQuadratic_polar_spec D.uniformizer i D.uniformizer_irreducible.ne_zero]

end LocalDensityMass.BasedLattice
