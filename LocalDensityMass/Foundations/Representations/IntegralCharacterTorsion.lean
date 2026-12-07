import LocalDensityMass.Lattice.RepresentationCharacterWeights

/-! Finite-order coordinate characters on an integral group.
The positive exponent is retained. The constant is fixed by the counit. -/
noncomputable section
namespace LocalDensityMass.IntegralCharacterTorsion
universe u
variable {k R : Type u} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R] [IsDomain R]

/-- A genuine finite-order element of a domain over a closed field is a scalar. -/
theorem exists_scalar_of_pow (a : R) {n : ℕ} (hn : 0 < n) (h : a^n = 1) :
    ∃ c : k, algebraMap k R c = a := by
  have hp : IsIntegral k (a^n) := by rw [h]; exact isIntegral_one
  have ha : IsIntegral k a := IsIntegral.of_pow hn hp
  let S := Algebra.adjoin k ({a} : Set R)
  letI : Algebra.IsIntegral k S := Algebra.IsIntegral.adjoin (by
    intro x hx
    have he : x = a := Set.mem_singleton_iff.mp hx
    rw [he]
    exact ha)
  let v : S := ⟨a,Algebra.subset_adjoin (Set.mem_singleton a)⟩
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := S)).2 v
  exact ⟨c,congrArg (fun z : S => (z : R)) hc⟩

/-- The counit anchor kills every finite-order coordinate character. -/
theorem eq_one_of_pow (a : R) {n : ℕ} (hn : 0 < n) (h : a^n = 1)
    (ε : R →ₐ[k] k) (hε : ε a = 1) : a = 1 := by
  obtain ⟨c,hc⟩ := exists_scalar_of_pow (k := k) a hn h
  have he : c = 1 := by
    have hz := congrArg ε hc
    simpa only [ε.commutes,Algebra.algebraMap_self_apply,hε] using hz
  rw [← hc,he,map_one]
end LocalDensityMass.IntegralCharacterTorsion
