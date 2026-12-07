import LocalDensityMass.Foundations.Representations.CommutativeRepresentationLine
import LocalDensityMass.Foundations.Representations.RationalQuotientRepresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Complete character flags for commutative scheme actions.
The successive quotient representations and their lines are constructions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R)

/-- A one-dimensional successive character,retaining the entire
quotient coaction on every vector in the enlarged subspace. -/
def characterStep (S W : Submodule k V) : Prop :=
  S < W ∧ Module.finrank k W = Module.finrank k S + 1 ∧ Stable δ W ∧
    ∃ a : R, ∀ v ∈ W, TensorProduct.map S.mkQ LinearMap.id (δ v) = S.mkQ v ⊗ₜ[k] a

/-- A pure quotient eigenvector enlarges by exactly one dimension. -/
theorem character_enlarge [Module.Finite k V] (S : Submodule k V) (hS : Stable δ S)
    (v : V) (hv : v ∉ S) (a : R)
    (ha : TensorProduct.map S.mkQ LinearMap.id (δ v) = S.mkQ v ⊗ₜ[k] a) :
    ∃ W, characterStep δ S W := by
  let W := S ⊔ Submodule.span k {v}
  let J : Submodule k V := LinearMap.ker
    (((TensorProduct.map S.mkQ LinearMap.id).comp δ) -
      ((TensorProduct.mk k (V ⧸ S) R).flip a).comp S.mkQ)
  have hSJ : S ≤ J := by
    intro x hx
    change TensorProduct.map S.mkQ LinearMap.id (δ x) - S.mkQ x ⊗ₜ[k] a = 0
    have hx0 : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    have hz : TensorProduct.map S.mkQ LinearMap.id (δ x) = 0 := hS hx
    rw [hz,hx0,TensorProduct.zero_tmul,sub_self]
  have hvJ : v ∈ J := by
    change TensorProduct.map S.mkQ LinearMap.id (δ v) - S.mkQ v ⊗ₜ[k] a = 0
    exact sub_eq_zero.mpr ha
  have hWJ : W ≤ J := sup_le hSJ ((Submodule.span_singleton_le_iff_mem v J).mpr hvJ)
  have he (x : V) (hx : x ∈ W) :
      TensorProduct.map S.mkQ LinearMap.id (δ x) = S.mkQ x ⊗ₜ[k] a := by
    exact sub_eq_zero.mp (hWJ hx)
  have hvW : v ∈ W := (show Submodule.span k {v} ≤ W from le_sup_right)
    (Submodule.mem_span_singleton_self v)
  have hSW : S < W := lt_of_le_of_ne le_sup_left (fun h => hv (h ▸ hvW))
  refine ⟨W,hSW,Submodule.finrank_sup_span_singleton hv,?_,a,he⟩
  intro x hx
  change TensorProduct.map W.mkQ LinearMap.id (δ x) = 0
  let q : V ⧸ S →ₗ[k] V ⧸ W := S.mapQ W LinearMap.id hSW.le
  have hq : TensorProduct.map W.mkQ (LinearMap.id : R →ₗ[k] R) =
      (TensorProduct.map q LinearMap.id).comp (TensorProduct.map S.mkQ LinearMap.id) := by
    ext z r
    rfl
  rw [hq,LinearMap.comp_apply,he x hx,TensorProduct.map_tmul,LinearMap.id_apply]
  change W.mkQ x ⊗ₜ[k] a = 0
  have hx0 : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
  rw [hx0,TensorProduct.zero_tmul]

/-- Complete base-field flag,including the zero-space singleton. -/
def hasCharacterFlag (S : Submodule k V) : Prop :=
  ∃ s : List (Submodule k V), s.IsChain (characterStep δ) ∧
    s.head? = some S ∧ s.getLast? = some ⊤ ∧ ∀ W ∈ s, Stable δ W

/-- Stable one-dimensional character steps construct a complete flag. -/
theorem character_flag_of_steps [Module.Finite k V]
    (hstep : ∀ S : Submodule k V, Stable δ S → S ≠ ⊤ → ∃ W, characterStep δ S W)
    (S : Submodule k V) (hS : Stable δ S) : hasCharacterFlag δ S := by
  classical
  induction S using WellFoundedGT.induction with
  | ind S ih =>
    by_cases ht : S = ⊤
    · subst S
      exact ⟨[⊤],List.isChain_singleton _,rfl,rfl,by simpa using hS⟩
    · obtain ⟨W,hW⟩ := hstep S hS ht
      obtain ⟨s,hs,hh,hl,hstable⟩ := ih W hW.1 hW.2.2.1
      cases s with
      | nil => simp at hh
      | cons U tail =>
        have he : U = W := Option.some.inj hh
        subst U
        refine ⟨S::W::tail,List.IsChain.cons_cons hW hs,rfl,
          List.getLast?_cons_cons.trans hl,?_⟩
        intro U hU
        rcases List.mem_cons.mp hU with hU | hU
        · simpa only [hU] using hS
        · exact hstable U hU
end LocalDensityMass.CoactionInvariants

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left] [IsCommMonObj E]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation E b)

/-- Every proper stable subspace has an one-dimensional character
extension,from the same quotient representation. -/
theorem commutative_character_step (S : Submodule k V)
    (hS : CoactionInvariants.Stable (coaction E b r) S) (hproper : S ≠ ⊤) :
    ∃ W, CoactionInvariants.characterStep (coaction E b r) S W := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  letI : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hproper
  let c := Module.finBasis k (V ⧸ S)
  obtain ⟨w,a,hw,ha,_⟩ := commutative_exists_character_line E c
    (quotientRepresentation E b r S hS c)
  rw [quotientRepresentation_coaction] at ha
  obtain ⟨v,rfl⟩ := S.mkQ_surjective w
  have hv : v ∉ S := fun h => hw ((Submodule.Quotient.mk_eq_zero S).mpr h)
  exact CoactionInvariants.character_enlarge (coaction E b r) S hS v hv a ha

/-- Complete base-field flag with entire one-dimensional character
quotient equations. Zero V/empty bases are included. -/
theorem commutative_character_flag :
    CoactionInvariants.hasCharacterFlag (coaction E b r) ⊥ := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  apply CoactionInvariants.character_flag_of_steps _ (commutative_character_step E b r)
  exact bot_le
omit [IsAlgClosed k] [IsCommMonObj E] in
/-- The whole step equation controls the operator modulo S
on every scalar algebra, not just on base-field vectors. -/
theorem character_step_all_scalar (S W : Submodule k V)
    (hS : CoactionInvariants.Stable (coaction E b r) S)
    (hstep : CoactionInvariants.characterStep (coaction E b r) S W) :
    ∃ a : coordinateRing E, ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (c : T) (x : V), x ∈ W →
      AlgebraTensorModule.lTensor T T S.mkQ (operators E b r T p (c ⊗ₜ[k] x)) =
        (c * AffineEtaleReduction.coordinates (coordinateRing E)
          (p ≫ (ComponentAffine.globalIso E).hom) a) ⊗ₜ[k] S.mkQ x := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  let bQ := Module.finBasis k (V ⧸ S)
  obtain ⟨a,ha⟩ := hstep.2.2.2
  refine ⟨a,?_⟩
  intro T _ _ p c x hx
  have he : coaction E bQ (quotientRepresentation E b r S hS bQ) (S.mkQ x) =
      S.mkQ x ⊗ₜ[k] a := by
    rw [quotientRepresentation_coaction,CoactionInvariants.quotient_mkQ]
    exact ha x hx
  have h := pure_coaction_evaluate E bQ (quotientRepresentation E b r S hS bQ)
    (S.mkQ x) a he T p c
  rw [quotientRepresentation_operators] at h
  rw [← quotientOperators_intertwine E b r S hS T p (c ⊗ₜ[k] x)]
  simpa only [AlgebraTensorModule.lTensor_tmul] using h

/-- The exact simple-representation consequence used in the commutative
branch of16.30. Simplicity is explicit;the line itself is constructed. -/
theorem commutative_simple_finrank [Nontrivial V]
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction E b r) S →
      S = ⊥ ∨ S = ⊤) : Module.finrank k V = 1 := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨W,hW⟩ := commutative_character_step E b r ⊥ bot_le bot_ne_top
  rcases hsimple W hW.2.2.1 with he | he
  · exact False.elim (hW.1.ne he.symm)
  · have hdim := hW.2.1
    rw [he] at hdim
    simpa only [finrank_top,finrank_bot,zero_add] using hdim

end LocalDensityMass.SchemeLinear
