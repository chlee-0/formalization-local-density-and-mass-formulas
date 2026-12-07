import QuadFormsKB.Lattices.Genus
import LocalDensityMass.Lattice.LocalLattice

/-! The integral bilinear Gram of the local basis in Hanke's product. -/

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB.Lattices

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv
local notation "M₀" => Submodule (𝓞 F) (Fin n → F)

private theorem local_integer_inclusion (z : 𝓞 F) :
    ιv (QuadFormsKB.LocalDensity.NF.ι v z) =
      algebraMap F Fv (algebraMap (𝓞 F) F z) := rfl

/-- An integral linear functional on the lattice generators stays integral
on their completed span. -/
private theorem integral_on_loc {M : M₀} (f : (Fin n → Fv) →ₗ[Fv] Fv)
    (hf : ∀ x ∈ M, ∃ z : 𝔬, ιv z = f (locVec v x))
    {x : Fin n → Fv} (hx : x ∈ loc v M) :
    ∃ z : 𝔬, ιv z = f x := by
  let I := LinearMap.range (Algebra.linearMap 𝔬 Fv)
  have h : loc v M ≤ I.comap (f.restrictScalars 𝔬) := by
    rw [loc, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact hf y hy
  exact h hx

/-- The integral bilinear pairing extends to the localized lattice.
The coefficient inclusion keeps the value of the same pairing. -/
theorem localized_pairing_integral
    (H₀ : Matrix (Fin n) (Fin n) (𝓞 F)) (M : M₀)
    (hM : ∀ x ∈ M, ∀ y ∈ M, ∃ z : 𝓞 F,
      algebraMap (𝓞 F) F z = (H₀.map (algebraMap (𝓞 F) F)).toBilin' x y)
    {x y : Fin n → Fv} (hx : x ∈ loc v M) (hy : y ∈ loc v M) :
    ∃ z : 𝔬, ιv z = ((H₀.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv).toBilin' x y := by
  let b := ((H₀.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv).toBilin'
  have hgen (u : Fin n → F) (hu : u ∈ M) (w : Fin n → F) (hw : w ∈ M) :
      ∃ z : 𝔬, ιv z = b (locVec v u) (locVec v w) := by
    obtain ⟨z, hz⟩ := hM u hu w hw
    refine ⟨QuadFormsKB.LocalDensity.NF.ι v z, ?_⟩
    have h := congrArg (algebraMap F Fv) hz
    simpa only [b, Matrix.toBilin'_apply, Matrix.map_apply, locVec_apply, map_sum, map_mul,
      local_integer_inclusion] using h
  exact integral_on_loc v (b.flip y)
    (fun u hu => integral_on_loc v (b (locVec v u)) (hgen u hu) hy) hx

/-- The exact columns of the basis matrix in the local action supply the
integral Gram used by the local density comparison. -/
theorem exists_localized_basedLattice
    (L₀ : BasedLattice (𝓞 F) F n) (M : M₀)
    (hM : ∀ x ∈ M, ∀ y ∈ M, ∃ z : 𝓞 F,
      algebraMap (𝓞 F) F z = (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y)
    (P : GL (Fin n) Fv) (hP : loc v M = locAct v P (std v)) :
    ∃ L : BasedLattice 𝔬 Fv n,
      L.gram.map ιv = P.valᵀ * ((L₀.gram.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv) * P.val := by
  classical
  let H := (L₀.gram.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv
  let G := P.valᵀ * H * P.val
  have hcol (i : Fin n) : P.val.col i ∈ loc v M := by
    rw [hP, mem_locAct]
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    · ext j
      simp [Matrix.mulVec_single_one, Matrix.col_apply]
  have hentry (i j : Fin n) : H.toBilin' (P.val.col i) (P.val.col j) = G i j := by
    simp only [H, G, Matrix.toBilin'_apply', Matrix.col_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hlift (i j : Fin n) : ∃ z : 𝔬, ιv z = G i j := by
    rw [← hentry]
    exact localized_pairing_integral v L₀.gram M hM (hcol i) (hcol j)
  choose gram hgram using hlift
  have hg : (Matrix.of gram).map ιv = G := by
    ext i j : 1
    exact hgram i j
  have hH : H.IsSymm := (L₀.gram_symmetric.map _).map _
  have hsG : G.IsSymm := by
    change Gᵀ = G
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]
  have hs : (Matrix.of gram).IsSymm := by
    change (Matrix.of gram)ᵀ = Matrix.of gram
    ext i j : 1
    apply IsFractionRing.injective 𝔬 Fv
    exact (hgram j i).trans ((congrArg (fun N : Matrix (Fin n) (Fin n) Fv => N i j)
      hsG.eq).trans (hgram i j).symm)
  refine ⟨⟨L₀.rank_pos, Matrix.of gram, hs, ?_⟩, hg⟩
  have hHmap : H = (L₀.gram.map (algebraMap (𝓞 F) F)).map (algebraMap F Fv) := by
    ext i j : 1
    simp only [H, Matrix.map_apply, local_integer_inclusion]
  have hdet : H.det ≠ 0 := by
    rw [hHmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (algebraMap F Fv).injective).2 L₀.generic_det_ne_zero
  have hdetP : P.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hdetP hdet) hdetP

end LocalDensityMass.MassFormula
