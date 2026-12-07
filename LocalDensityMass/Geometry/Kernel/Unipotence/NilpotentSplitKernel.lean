import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The nilpotent-ideal argument in the proof of Hopf-image faithful flatness.
No finite generation of the modules or splitting of the ideal is assumed.
The projectivity hypothesis below applies to the base-changed target module;
it is not a certificate that the image projection is flat. -/
noncomputable section
open scoped Pointwise
namespace LocalDensityMass.NilpotentSplitKernel
universe u v w
variable {R : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {P : Type w} [AddCommGroup P] [Module R P]

/-- Nilpotent Nakayama for an arbitrary module, including infinite modules. -/
theorem eq_bot_of_le_smul (I : Ideal R) {n : ℕ} (hn : I ^ n = ⊥)
    (N : Submodule R M) (hN : N ≤ I • N) : N = ⊥ := by
  have hp (j : ℕ) : N ≤ I ^ j • N := by
    induction j with
    | zero => simpa using (le_refl N)
    | succ j ih =>
      calc
        N ≤ I • N := hN
        _ ≤ I • (I ^ j • N) := smul_le_smul_left I ih
        _ = I ^ (j + 1) • N := by rw [pow_succ', Submodule.mul_smul]
  apply le_antisymm _ bot_le
  simpa [hn] using hp n

/-- A whole quotient has no remaining elements if its generators lift modulo
a nilpotent ideal. No finite generating set is needed. -/
theorem eq_top_of_sup_smul (I : Ideal R) {n : ℕ} (hn : I ^ n = ⊥)
    (N : Submodule R M) (hN : N ⊔ I • (⊤ : Submodule R M) = ⊤) : N = ⊤ := by
  have hmap := congrArg (Submodule.map N.mkQ) hN
  rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr N.mkQ_surjective] at hmap
  have hz : N.map N.mkQ = ⊥ := by
    apply bot_unique
    rintro _ ⟨x, hx, rfl⟩
    change N.mkQ x = 0
    exact (Submodule.Quotient.mk_eq_zero N).mpr hx
  simp only [hz, bot_sup_eq] at hmap
  have ht : (⊤ : Submodule R (M ⧸ N)) = ⊥ :=
    eq_bot_of_le_smul I hn ⊤ hmap.symm.le
  apply top_unique
  intro x _
  have hx : N.mkQ x ∈ (⊥ : Submodule R (M ⧸ N)) := ht ▸ Submodule.mem_top
  change N.mkQ x = 0 at hx
  exact (Submodule.Quotient.mk_eq_zero N).mp hx

/-- The split projection onto a kernel is constructed from a right
inverse; its range is the entire kernel. -/
theorem projection_range (f : M →ₗ[R] P) (s : P →ₗ[R] M)
    (hs : f.comp s = LinearMap.id) :
    LinearMap.range (LinearMap.id - s.comp f) = LinearMap.ker f := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change f (x - s (f x)) = 0
    have h := LinearMap.congr_fun hs (f x)
    simpa using sub_eq_zero.mpr h.symm
  · intro x hx
    refine ⟨x, ?_⟩
    change x - s (f x) = x
    rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]

/-- A split kernel inside the nilpotent multiple of the ambient module vanishes.
This uses a genuine module splitting, not a vector-space complement to the ideal. -/
theorem injective_of_split (I : Ideal R) {n : ℕ} (hn : I ^ n = ⊥)
    (f : M →ₗ[R] P) (s : P →ₗ[R] M) (hs : f.comp s = LinearMap.id)
    (hk : LinearMap.ker f ≤ I • (⊤ : Submodule R M)) : Function.Injective f := by
  let p : M →ₗ[R] M := LinearMap.id - s.comp f
  have hp : LinearMap.range p = LinearMap.ker f := projection_range f s hs
  have hfix : (LinearMap.ker f).map p = LinearMap.ker f := by
    apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact hp.le ⟨x, rfl⟩
    · intro x hx
      refine ⟨x, hx, ?_⟩
      change x - s (f x) = x
      rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  have hle : LinearMap.ker f ≤ I • LinearMap.ker f := by
    calc
      LinearMap.ker f = (LinearMap.ker f).map p := hfix.symm
      _ ≤ (I • (⊤ : Submodule R M)).map p := Submodule.map_mono hk
      _ = I • LinearMap.ker f := by
        rw [Submodule.map_smul'', Submodule.map_top, hp]
  exact LinearMap.ker_eq_bot.mp (eq_bot_of_le_smul I hn _ hle)

/-- Projectivity supplies the required splitting. The modules may have any
rank, and the nilpotent ideal may be zero. -/
theorem bijective_of_projective [Module.Projective R P] (I : Ideal R)
    {n : ℕ} (hn : I ^ n = ⊥) (f : M →ₗ[R] P)
    (hf : Function.Surjective f)
    (hk : LinearMap.ker f ≤ I • (⊤ : Submodule R M)) : Function.Bijective f := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨injective_of_split I hn f s hs hk, hf⟩

/-- A specified family of generators lifting modulo a nilpotent ideal spans
the whole module; its index type need not be finite. -/
theorem linearCombination_surjective {ι : Type*} (I : Ideal R)
    {n : ℕ} (hn : I ^ n = ⊥) (e : ι → M)
    (he : Submodule.span R (Set.range e) ⊔ I • (⊤ : Submodule R M) = ⊤) :
    Function.Surjective (Finsupp.linearCombination R e) := by
  apply LinearMap.range_eq_top.mp
  rw [Finsupp.range_linearCombination]
  exact eq_top_of_sup_smul I hn _ he

/-- The map of whole module quotients induced by a linear map. -/
def reduction (I : Ideal R) (f : M →ₗ[R] P) :
    (M ⧸ I • (⊤ : Submodule R M)) →ₗ[R] (P ⧸ I • (⊤ : Submodule R P)) :=
  (I • (⊤ : Submodule R M)).mapQ (I • (⊤ : Submodule R P)) f (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'', Submodule.map_top]
    exact smul_le_smul_left I le_top)

/-- Whole residue injectivity implies exactly the kernel containment needed
above. This implication has no projectivity or nilpotence premise. -/
theorem ker_le_of_reduction_injective (I : Ideal R) (f : M →ₗ[R] P)
    (h : Function.Injective (reduction I f)) :
    LinearMap.ker f ≤ I • (⊤ : Submodule R M) := by
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply h
  change Submodule.Quotient.mk (f x) = reduction I f 0
  rw [LinearMap.mem_ker.mp hx, map_zero]
  rfl

/-- A surjective map onto a projective module is an isomorphism if its reduction modulo a nilpotent ideal is injective. -/
theorem bijective_of_reduction [Module.Projective R P] (I : Ideal R)
    {n : ℕ} (hn : I ^ n = ⊥) (f : M →ₗ[R] P)
    (hf : Function.Surjective f) (h : Function.Injective (reduction I f)) :
    Function.Bijective f :=
  bijective_of_projective I hn f hf (ker_le_of_reduction_injective I f h)

/-- A family lifting a residue basis is itself a basis of a projective module,
without any finite-rank assumption. This is the base-changed presentation step
in the nilpotent augmentation argument. -/
theorem exists_basis_lifting [Module.Projective R M] {ι : Type*} (I : Ideal R)
    {n : ℕ} (hn : I ^ n = ⊥) (e : ι → M)
    (he : Submodule.span R (Set.range e) ⊔ I • (⊤ : Submodule R M) = ⊤)
    (hi : Function.Injective (reduction I (Finsupp.linearCombination R e))) :
    ∃ b : Module.Basis ι R M, ∀ i, b i = e i := by
  let E := LinearEquiv.ofBijective (Finsupp.linearCombination R e)
    (bijective_of_reduction I hn _ (linearCombination_surjective I hn e he) hi)
  refine ⟨Module.Basis.ofRepr E.symm, ?_⟩
  intro i
  change E (Finsupp.single i 1) = e i
  simp [E]

end LocalDensityMass.NilpotentSplitKernel
