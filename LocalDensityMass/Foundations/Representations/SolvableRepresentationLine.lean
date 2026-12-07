import LocalDensityMass.Foundations.Representations.SimpleSubspaceRepresentation
import LocalDensityMass.Foundations.GroupSchemes.CommutatorImageLine
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.CommutatorDimensionDrop

/-! Finite-natural Lie--Kolchin induction on the same smooth connected
commutator subgroup. Intrinsic weights are PRODUCED by the smaller-group IH. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction CommutatorWords
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Strong induction quantifies over ALL nonzero genuine representations,so
its smaller-group application actually produces the missing derived weight. -/
theorem solvable_exists_pure_line_of_dimension (g : ℕ) :
    ∀ (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
      [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
      [Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)],
      topologicalKrullDim G.left = (g : WithBot ENat) →
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Nontrivial V]
        (n : ℕ) (b : Basis (Fin n) k V) (r : Representation G b),
        ∃ v : V, ∃ a : coordinateRing G,v ≠ 0 ∧ coaction G b r v = v ⊗ₜ[k] a := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro G _ _ _ _ _ _ hdim V _ _ _ n b r
    classical
    by_cases hcomm : IsCommMonObj G
    · letI := hcomm
      obtain ⟨v,a,hv,ha,_,_⟩ := commutative_exists_character_line G b r
      exact ⟨v,a,hv,ha⟩
    · obtain ⟨S,hS,e,cS,hS0,hsimple⟩ := exists_simple_subrepresentation G b r
      obtain ⟨w,hwS,hw⟩ := (Submodule.ne_bot_iff _).mp hS0
      letI : Nontrivial S := ⟨⟨⟨w,hwS⟩,0,by intro he;exact hw (congrArg Subtype.val he)⟩⟩
      let s := subspaceRepresentation G b r S hS cS
      let C := closureObject G
      letI : GrpObj C := closureGroup G
      letI : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
      letI : IsAffine C.left := (closure_geometry G).1
      letI : LocallyOfFiniteType C.hom := (closure_geometry G).2.1
      letI : Smooth C.hom := closure_smooth G
      letI : ConnectedSpace C.left := closure_connected G
      letI : Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ C) :=
        closure_points_solvable G _
      letI : Coalgebra k (coordinateRing C) := representationCoordinateCoalgebra C
      obtain ⟨g',c,hg,hc,hcg⟩ := closure_nat_dimension_drop G hcomm
      have hgg : g' = g := by exact_mod_cast (hg.symm.trans hdim)
      subst g'
      let ρ := restrictRepresentation cS s (closureInclusion G)
      obtain ⟨v,a,hv,ha⟩ := ih c hcg C hc S e cS ρ
      let χ := characterOfPure C cS ρ v hv a ha
      have hχ : coaction C cS ρ v = v ⊗ₜ[k] χ.val := ha
      have hocc : characterSpace C cS ρ χ ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
        ⟨v,(mem_characterSpace C cS ρ χ v).mpr hχ,hv⟩
      let weight : derivedWeights G cS s := ⟨χ,hocc⟩
      obtain ⟨v',a',hv',ha',_,_⟩ := simple_exists_ambient_character_line G cS s hsimple weight
      refine ⟨v'.val,a',?_,?_⟩
      · intro hz
        exact hv' (Subtype.ext hz)
      · rw [← subspaceRepresentation_intertwine G b r S hS cS v',ha']
        rfl

variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
  [Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)]
  {V : Type u} [AddCommGroup V] [Module k V]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)
local instance solvableCoordinates : GrpObj (affine (A := k) (coordinateRing G)) :=
  AffineFieldFlat.coordinateGroup G

/-- Whole character line, with NO supplied derived weight/simplicity. -/
theorem solvable_exists_character_line [Nontrivial V] :
    ∃ v : V, ∃ a : coordinateRing G,v ≠ 0 ∧ coaction G b r v = v ⊗ₜ[k] a ∧
      comultiplication (A := k) (coordinateRing G) a = a ⊗ₜ[k] a ∧
      counit (A := k) (coordinateRing G) a = 1 := by
  obtain ⟨g,_,_,hg,_,_,_⟩ := GroupSchemeKernel.nat_dimensions (𝟙 G) (by infer_instance)
  obtain ⟨v,a,hv,ha⟩ := solvable_exists_pure_line_of_dimension g G hg V n b r
  let χ := characterOfPure G b r v hv a ha
  exact ⟨v,a,hv,ha,coordinateCharacter_laws G χ⟩

/-- Every scalar equation for the ambient line. -/
theorem solvable_exists_all_scalar_line [Nontrivial V] :
    ∃ v : V, ∃ a : coordinateRing G,v ≠ 0 ∧ coaction G b r v = v ⊗ₜ[k] a ∧
      comultiplication (A := k) (coordinateRing G) a = a ⊗ₜ[k] a ∧
      counit (A := k) (coordinateRing G) a = 1 ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G) (t : T),
        operators G b r T p (t ⊗ₜ[k] v) =
          (t * coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom) a) ⊗ₜ[k] v := by
  obtain ⟨v,a,hv,ha,hd,he⟩ := solvable_exists_character_line G b r
  exact ⟨v,a,hv,ha,hd,he,pure_coaction_evaluate G b r v a ha⟩

/-- one-dimensional character extensions through same quotient representations. -/
theorem solvable_character_step (S : Submodule k V)
    (hS : CoactionInvariants.Stable (coaction G b r) S) (hproper : S ≠ ⊤) :
    ∃ W,CoactionInvariants.characterStep (coaction G b r) S W := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  letI : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hproper
  let c := Module.finBasis k (V ⧸ S)
  obtain ⟨w,a,hw,ha,_⟩ := solvable_exists_character_line G c (quotientRepresentation G b r S hS c)
  rw [quotientRepresentation_coaction] at ha
  obtain ⟨v,rfl⟩ := S.mkQ_surjective w
  exact CoactionInvariants.character_enlarge _ S hS v
    (fun h => hw ((Submodule.Quotient.mk_eq_zero S).mpr h)) a ha

/-- Complete whole-coaction character flag,including zero V/empty basis. -/
theorem solvable_character_flag : CoactionInvariants.hasCharacterFlag (coaction G b r) ⊥ := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  apply CoactionInvariants.character_flag_of_steps _ (solvable_character_step G b r)
  exact bot_le
/-- The simple-representation classification, without an occurring-weight premise. -/
theorem solvable_simple_finrank [Nontrivial V]
    (hsimple : ∀ S : Submodule k V,CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤) :
    Module.finrank k V = 1 := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨W,hW⟩ := solvable_character_step G b r ⊥ bot_le bot_ne_top
  rcases hsimple W hW.2.2.1 with he | he
  · exact False.elim (hW.1.ne he.symm)
  · have hdim := hW.2.1
    rw [he] at hdim
    simpa only [finrank_top,finrank_bot,zero_add] using hdim
end LocalDensityMass.SchemeLinear
