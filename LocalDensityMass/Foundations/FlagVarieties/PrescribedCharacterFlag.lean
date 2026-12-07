import LocalDensityMass.Foundations.Representations.SolvableRepresentationLine
import LocalDensityMass.Foundations.Representations.ProjectiveLineCharacter

/-! The Lie--Kolchin flag through a prescribed invariant line, as required in
Milne 17.9. These are base-field subspaces and whole coactions;
no flag variety or closed-orbit assertion is made here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R)

/-- A whole pure coaction makes the prescribed line stable. -/
theorem span_stable_of_pure (v : V) (a : R) (ha : δ v = v ⊗ₜ[k] a) :
    Stable δ (Submodule.span k {v}) := by
  apply Submodule.span_le.mpr
  intro x hx
  have hxv : x = v := Set.mem_singleton_iff.mp hx
  subst x
  change TensorProduct.map (Submodule.span k {v}).mkQ LinearMap.id (δ v) = 0
  rw [ha,TensorProduct.map_tmul,LinearMap.id_apply]
  have hz : (Submodule.span k {v}).mkQ v = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self v)
  rw [hz]
  exact TensorProduct.zero_tmul _ _

/-- The prescribed nonzero pure line is the first character step. -/
theorem bottom_characterStep_span [Module.Finite k V] (v : V) (hv : v ≠ 0)
    (a : R) (ha : δ v = v ⊗ₜ[k] a) :
    characterStep δ ⊥ (Submodule.span k {v}) := by
  have hvbot : v ∉ (⊥ : Submodule k V) := by simpa using hv
  have hlt : (⊥ : Submodule k V) < Submodule.span k {v} :=
    lt_of_le_of_ne bot_le (fun h => hvbot (h ▸ Submodule.mem_span_singleton_self v))
  refine ⟨hlt,?_,
    span_stable_of_pure δ v a ha,a,?_⟩
  · simp only [finrank_bot,zero_add,finrank_span_singleton hv]
  · intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [map_smul,ha,TensorProduct.map_tmul,LinearMap.id_apply,
      TensorProduct.smul_tmul']
end LocalDensityMass.CoactionInvariants

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
section Line
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)

/-- Preservation on every scheme supplies the pure universal coaction.
The affine Gamma equivalence transports the entire matrix equation. -/
theorem pure_coaction_of_scheme_line (v : V)
    (hl : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
      ∃ c : NaiveOrthogonal.globalRing X,
        (RepresentationOrbit.arrays G b r X p).matrix.mulVec
          (PrimitiveLine.extend _ (b.repr v)) = c • PrimitiveLine.extend _ (b.repr v)) :
    ∃ a : coordinateRing G, coaction G b r v = v ⊗ₜ[k] a := by
  let T : Type u := coordinateRing G
  let p := universalPoint G
  let e : NaiveOrthogonal.globalRing (AffineEtaleReduction.affine (A := k) T) ≃ₐ[k] T :=
    NaiveOrthogonal.affineGlobalEquiv (A := k) T
  obtain ⟨c,hc⟩ := hl (AffineEtaleReduction.affine (A := k) T) p
  have hm : (matrixPoints G b r T p).matrix.mulVec (PrimitiveLine.extend T (b.repr v)) =
      e c • PrimitiveLine.extend T (b.repr v) := by
    exact PrimitiveLine.line_map (b.repr v) e.toAlgHom _ c hc
  have ho : operators G b r T p (1 ⊗ₜ[k] v) = e c ⊗ₜ[k] v := by
    apply (b.baseChange T).equivFun.injective
    funext i
    change (b.baseChange T).repr (operators G b r T p (1 ⊗ₜ[k] v)) i =
      (b.baseChange T).repr (e c ⊗ₜ[k] v) i
    rw [operators_toLin,Matrix.repr_toLin]
    have hleft : ⇑((b.baseChange T).repr (1 ⊗ₜ[k] v)) =
        PrimitiveLine.extend T (b.repr v) := by
      funext j
      rw [Basis.baseChange_repr_tmul]
      simp only [Algebra.smul_def,mul_one]
      rfl
    rw [hleft,Basis.baseChange_repr_tmul]
    change (matrixPoints G b r T p).matrix.mulVec (PrimitiveLine.extend T (b.repr v)) i =
      algebraMap k T (b.repr v i) * e c
    rw [mul_comm]
    exact congrFun hm i
  refine ⟨e c,?_⟩
  change (TensorProduct.comm k T V) (operators G b r T p (1 ⊗ₜ[k] v)) = _
  rw [ho,TensorProduct.comm_tmul]
end Line

variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
  [Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)

/-- Lie--Kolchin extends ANY prescribed stable subspace, using the quotient representations. It includes the singleton flag when S is top. -/
theorem solvable_character_flag_from (S : Submodule k V)
    (hS : CoactionInvariants.Stable (coaction G b r) S) :
    CoactionInvariants.hasCharacterFlag (coaction G b r) S := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  exact CoactionInvariants.character_flag_of_steps _ (solvable_character_step G b r) S hS

/-- The same prescribed nonzero line is the first nonzero member of a whole
character flag; no replacement eigenline is chosen. -/
theorem solvable_character_flag_through_line (v : V) (hv : v ≠ 0)
    (a : coordinateRing G) (ha : coaction G b r v = v ⊗ₜ[k] a) :
    ∃ tail : List (Submodule k V),
      (⊥ :: Submodule.span k {v} :: tail).IsChain
        (CoactionInvariants.characterStep (coaction G b r)) ∧
      (⊥ :: Submodule.span k {v} :: tail).getLast? = some ⊤ ∧
      ∀ W ∈ (⊥ :: Submodule.span k {v} :: tail),
        CoactionInvariants.Stable (coaction G b r) W := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨s,hs,hh,hl,hstable⟩ := solvable_character_flag_from G b r
    (Submodule.span k {v}) (CoactionInvariants.span_stable_of_pure _ v a ha)
  cases s with
  | nil => simp at hh
  | cons W tail =>
    have he : W = Submodule.span k {v} := Option.some.inj hh
    subst W
    refine ⟨tail,List.IsChain.cons_cons
      (CoactionInvariants.bottom_characterStep_span _ v hv a ha) hs,
      List.getLast?_cons_cons.trans hl,?_⟩
    intro W hW
    rcases List.mem_cons.mp hW with hW | hW
    · subst W
      exact bot_le
    · exact hstable W hW
end LocalDensityMass.SchemeLinear
