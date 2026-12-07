import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFixedFieldDescent

/-! Finite Galois sums for semilinear scalar recovery. No averaging by
an inverse group order, normal-basis certificate, or descended-model input. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass
universe u
namespace FiniteSemilinear
variable {k E R : Type u} [Field k] [Field E] [Algebra k E]
  [FiniteDimensional k E] [CommRing R] [Algebra E R] [Algebra k R]

/-- Independence of the field automorphisms gives finite
coefficients selecting the identity automorphism. -/
theorem exists_identity_coefficients :
    letI := Classical.decEq (E ≃ₐ[k] E)
    ∃ (I : Type u) (_ : Fintype I) (a d : I → E),
      ∀ σ : E ≃ₐ[k] E, ∑ i, d i * σ (a i) = if σ = 1 then 1 else 0 := by
  classical
  let e := Module.Free.chooseBasis k E
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex k E)
  have hs : Submodule.span E (Set.range fun i (σ : E ≃ₐ[k] E) => σ (e i)) = ⊤ := by
    apply span_flip_eq_top_iff_linearIndependent.mpr
    exact ((linearIndependent_algHom_toLinearMap k E E).comp _
      (algEquivEquivAlgHom k E).injective).map' _ (e.constr E).symm.ker
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp
    (hs ▸ Submodule.mem_top (x := Pi.single (1 : E ≃ₐ[k] E) 1))
  refine ⟨_, inferInstance, e, d, ?_⟩
  intro σ
  have h := congrFun hd σ
  simpa [Pi.single_apply, eq_comm] using h

/-- The literal finite semilinear sum retains all scalar coefficients. -/
def average (Φ : (E ≃ₐ[k] E) →* (R ≃ₐ[k] R)) (a : E) (v : R) : R :=
  ∑ σ : E ≃ₐ[k] E, algebraMap E R (σ a) * Φ σ v

/-- Every finite semilinear sum is invariant, from the group and
coefficient laws. No characteristic restriction or division by group order. -/
theorem average_fixed (Φ : (E ≃ₐ[k] E) →* (R ≃ₐ[k] R))
    (hcoeff : ∀ σ a, Φ σ (algebraMap E R a) = algebraMap E R (σ a))
    (a : E) (v : R) (τ : E ≃ₐ[k] E) : Φ τ (average Φ a v) = average Φ a v := by
  classical
  simp only [average, map_sum, map_mul, hcoeff]
  have hprod (σ : E ≃ₐ[k] E) :
      Φ τ (Φ σ v) = Φ (τ * σ) v := by rw [map_mul]; rfl
  simp only [hprod, ← AlgEquiv.mul_apply]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : E ≃ₐ[k] E => algebraMap E R (σ a) * Φ σ v)

/-- Finite invariant sums span every element over the scalar field. -/
theorem exists_invariant_decomposition (Φ : (E ≃ₐ[k] E) →* (R ≃ₐ[k] R))
    (hcoeff : ∀ σ a, Φ σ (algebraMap E R a) = algebraMap E R (σ a)) (v : R) :
    ∃ (I : Type u) (_ : Fintype I) (d : I → E) (w : I → R),
      (∀ i σ, Φ σ (w i) = w i) ∧ ∑ i, algebraMap E R (d i) * w i = v := by
  classical
  obtain ⟨I, hI, a, d, hd⟩ := exists_identity_coefficients (k := k) (E := E)
  letI := hI
  refine ⟨I, hI, d, fun i => average Φ (a i) v, ?_, ?_⟩
  · intro i σ
    exact average_fixed Φ hcoeff (a i) v σ
  · simp only [average, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (σ : E ≃ₐ[k] E) :
        (∑ i, algebraMap E R (d i) * (algebraMap E R (σ (a i)) * Φ σ v)) =
          algebraMap E R (if σ = 1 then 1 else 0) * Φ σ v := by
      rw [← hd σ, map_sum, Finset.sum_mul]
      congr 1
      ext i
      rw [map_mul, mul_assoc]
    simp only [hterm]
    simp

end FiniteSemilinear
namespace SemilinearFunctions
variable {k K C : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
variable (t : (K ≃ₐ[k] K) → C ≃ C)

omit [PerfectField k] [IsAlgClosed K] [Algebra.IsAlgebraic k K] in
/-- Semilinearity of the function automorphism. -/
theorem scalarEquiv_smul (σ : K ≃ₐ[k] K) (a : K) (f : C → K) :
    scalarEquiv σ (t σ) (a • f) = σ a • scalarEquiv σ (t σ) f := by
  ext c
  exact σ.map_mul a (f (t σ c))

/-- A scalar fixed by every closure automorphism lies in the base field. The proved fixed-field equality supplies this implication. -/
theorem fixed_scalar_range (x : K) (hx : ∀ σ : K ≃ₐ[k] K, σ x = x) :
    ∃ a : k, algebraMap k K a = x := by
  apply IntermediateField.mem_bot.mp
  rw [← algebraicClosure_fixedField_fixingSubgroup (⊥ : IntermediateField k K),
    IntermediateField.mem_fixedField_iff]
  intro σ _
  exact hx σ

/-- Finite κ-independent invariant functions remain independent over K.
The coefficients of a minimal relation are forced into κ, without a group-order
inverse or a supplied linear-disjointness certificate. -/
theorem invariant_linearIndepOn (s : Finset (equivFixedSubalgebra
    (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ)))) :
    LinearIndepOn k id (s : Set (equivFixedSubalgebra
        (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ)))) →
      LinearIndepOn K (fun f : equivFixedSubalgebra
        (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ)) => f.val) (s : Set (equivFixedSubalgebra
          (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ)))) := by
  classical
  have : IsEmpty ((∅ : Finset (equivFixedSubalgebra
      (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ)))) :
      Set (equivFixedSubalgebra (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ)))) := by simp
  refine Finset.induction_on s (fun _ => linearIndependent_empty_type)
    fun a s has ih hs => ?_
  rw [Finset.coe_insert] at hs ⊢
  rw [linearIndepOn_insert (mt Finset.mem_coe.1 has)] at hs
  rw [linearIndepOn_insert (mt Finset.mem_coe.1 has)]
  refine ⟨ih hs.1, fun ha => ?_⟩
  rw [Finsupp.mem_span_image_iff_linearCombination] at ha
  obtain ⟨l, hl, hla⟩ := ha
  rw [Finsupp.linearCombination_apply_of_mem_supported K hl] at hla
  have hfix (i) (his : i ∈ s) (σ : K ≃ₐ[k] K) : σ (l i) = l i := by
    apply eq_of_sub_eq_zero
    apply (linearIndependent_iff'.mp (ih hs.1)) s.attach
      (fun i => σ (l i.val) - l i.val) _ ⟨i, his⟩ (Finset.mem_attach _ _)
    refine (Finset.sum_attach s (fun i => (σ (l i) - l i) • i.val)).trans ?_
    simp only [sub_smul, Finset.sum_sub_distrib]
    have hh := congrArg (scalarEquiv σ (t σ)) hla
    rw [map_sum] at hh
    have hterm (i) :
        scalarEquiv σ (t σ) (l i • i.val) = σ (l i) • i.val := by
      rw [scalarEquiv_smul, i.property σ]
    simp only [hterm, a.property σ] at hh
    rw [hh, hla, sub_self]
  choose b hb using (fun i : s => fixed_scalar_range (l i.val)
    (fun σ => hfix i.val i.property σ))
  apply hs.2
  have heq : ∑ i : s, b i • i.val = a := by
    apply Subtype.ext
    change (equivFixedSubalgebra (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ))).val
      (∑ i : s, b i • i.val) = a.val
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Finset.sum_attach s (fun i => l i • i.val)).trans hla)
    rw [map_smul]
    change b i • i.val.val = l i.val • i.val.val
    rw [← IsScalarTower.algebraMap_smul K (b i) i.val.val, hb i]
  rw [← heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i.val, i.property, rfl⟩)

/-- Arbitrary independent families of invariant functions retain their
independence after scalar extension, by finite-subfamily detection. -/
theorem invariant_linearIndependent {ι : Type u}
    (v : ι → equivFixedSubalgebra (fun σ : K ≃ₐ[k] K => scalarEquiv σ (t σ)))
    (hv : LinearIndependent k v) : LinearIndependent K (fun i => (v i).val) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  have hk := invariant_linearIndepOn t (s.image v) (by
    rw [Finset.coe_image]
    exact hv.linearIndepOn_id.mono (Set.image_subset_range _ _))
  rw [Finset.coe_image] at hk
  exact hk.comp_of_image hv.injective.injOn

end SemilinearFunctions

end LocalDensityMass
