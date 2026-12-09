import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientAdaptedTail
import LocalDensityMass.Foundations.OrthogonalGroups.IntrinsicRadical
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalNormCodimension
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The normalized two-head Gram on the norm image. -/

noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F (n + 2)) (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "e" => D.ramificationIndex
local instance adaptedTailBasisPairingModule : Module κ (L.PairingNondegenerateQuotient π 0) :=
  L.pairingNondegenerateModule π 0 D.reduction D.reduction_kernel D.reduction_surjective

/-- At codimension two the images of the same adapted tail vectors form a basis of
the norm image. In that basis the pairing matrix is the reduction of the
trailing principal block of the integral adapted Gram. -/
theorem normImage_exists_basis_adaptedTail_toMatrix
    (hM : L.IsModular π 0) (hμ : L.normImageDefect D 0 = 2)
    (v : Module.Basis (Fin (n + 2)) A ↥(L.pairingLattice π 0))
    (hv : L.IsNormAdaptedBasis D 0 v)
    (hord : ∀ a b : Fin (n + 2), a.val = 0 → b.val = 1 →
      (min (DVR.idealExponent π hπ (Ideal.span {L.Q (v a : Fin (n + 2) → A)}))
        ((e + 0 : ℕ) : ℕ∞)).toNat ≤
      (min (DVR.idealExponent π hπ (Ideal.span {L.Q (v b : Fin (n + 2) → A)}))
        ((e + 0 : ℕ) : ℕ∞)).toNat)
    (hν : L.canonicalNormExponent π hπ 0 < e)
    (hω : L.canonicalWeightExponent π hπ 0 < e) :
    ∃ basis : Module.Basis (Fin n) κ (L.NormImage D 0),
      (∀ a, (basis a : L.PairingNondegenerateQuotient π 0) =
        (L.pairingRadicalIn D 0).mkQ (v a.succ.succ)) ∧
      LinearMap.BilinForm.toMatrix basis (L.normImagePairing D 0) =
        (Matrix.submatrix (fun a b : Fin (n + 2) => L.h (v a) (v b))
          (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).map D.reduction := by
  haveI := L.pairingNondegenerate_finiteDimensional 0 D
  let W := L.normImage D 0
  let X := L.pairingRadicalIn D 0
  let t : Fin n → Fin (n + 2) := Fin.succ ∘ Fin.succ
  have ht (a : Fin n) : 2 ≤ (t a).val := by simp [t]
  have hspan := L.normImage_eq_span_adaptedTail D v hv hord hν hω
  let w : Fin n → ↥W := fun a => ⟨X.mkQ (v (t a)), by
    change X.mkQ (v (t a)) ∈ L.normImage D 0
    rw [hspan]
    exact Submodule.subset_span ⟨⟨t a, ht a⟩, rfl⟩⟩
  have hrange : Set.range (W.subtype ∘ w) =
      Set.range (fun a : {j : Fin (n + 2) // 2 ≤ j.val} => X.mkQ (v a.val)) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨t a, ht a⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      let b : Fin n := ⟨a.val.val - 2, by have := a.val.isLt; have := a.property; omega⟩
      have hb : t b = a.val := by
        apply Fin.ext
        have := a.property
        dsimp [t, b]
        omega
      exact ⟨b, by change X.mkQ (v (t b)) = _; rw [hb]⟩
  have hW : (⊤ : Submodule κ ↥W) ≤ Submodule.span κ (Set.range w) := by
    have heq : (Submodule.span κ (Set.range w)).map W.subtype =
        (⊤ : Submodule κ ↥W).map W.subtype := by
      rw [Submodule.map_span, ← Set.range_comp, hrange, Submodule.map_subtype_top]
      exact hspan.symm
    exact (Submodule.map_injective_of_injective W.injective_subtype heq).ge
  have hdim : Fintype.card (Fin n) = Module.finrank κ ↥W := by
    have h := W.finrank_quotient_add_finrank
    change Module.finrank κ (L.PairingNondegenerateQuotient π 0 ⧸ L.normImage D 0) +
      Module.finrank κ ↥W = _ at h
    rw [← L.normImageDefect_eq_codim D 0, hμ, L.canonicalPairingQuotient_finrank 0 D,
      hM.jordanRank L D] at h
    rw [Fintype.card_fin]
    omega
  let b := basisOfTopLeSpanOfCardEqFinrank w hW hdim
  have hb (a : Fin n) : b a = w a := by simp [b]
  refine ⟨b, fun a => congrArg Subtype.val (hb a), ?_⟩
  ext a c
  rw [LinearMap.BilinForm.toMatrix_apply, hb, hb]
  change D.reduction (L.integralPairingValue π 0 (v (t a)) (v (t c))) =
    D.reduction (L.h (v (t a)) (v (t c)))
  congr 1
  simpa only [pow_zero, one_mul] using L.integralPairingValue_spec π 0 (v (t a)) (v (t c))

end LocalDensityMass.BasedLattice
