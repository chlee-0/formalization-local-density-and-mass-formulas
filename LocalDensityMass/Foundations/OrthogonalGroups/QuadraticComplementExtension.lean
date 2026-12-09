import LocalDensityMass.Foundations.OrthogonalGroups.EvenOrthogonalNormalFixedSpace
import LocalDensityMass.Geometry.Residual.SymplecticComplement

/-! Whole quadratic complement extension and its even symmetry words.
These constructions retain Q, rather than merely its characteristic-two polar
form, and provide the word comparison for recursive hyperbolic actors. -/
noncomputable section
open Module Submodule
universe u
namespace LocalDensityMass.Quadratic
variable {K V : Type u} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (P C : Submodule K V) (hPC : IsCompl P C)
  (horth : ∀ (p : P) (c : C), QuadraticMap.polar Q p c = 0)

/-- The restriction of the entire quadratic form to the complement. -/
def complementQuadratic : QuadraticForm K C := Q.comp C.subtype

omit [CharP K 2] in
include horth in
/-- Identity on one summand and a true Q-isometry on its complement preserve
THE whole quadratic form, including its cross term. -/
theorem quadraticComplementExtension_preserves
    (g : orthogonalGroup (complementQuadratic Q C)) (x : V) :
    Q (complementExtension P C hPC g.val x) = Q x := by
  obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
  change Q (complementExtension P C hPC g.val ((p:V)+(c:V))) = _
  rw [complementExtension_sum]
  have hg : Q (g.val c : V) = Q (c:V) := g.property c
  change Q ((p:V)+(g.val c:V)) = Q ((p:V)+(c:V))
  rw [QuadraticMap.map_add Q,QuadraticMap.map_add Q,horth,horth,hg]

/-- Q-orthogonal group homomorphism, not a polar-only map. -/
def quadraticComplementExtensionHom :
    orthogonalGroup (complementQuadratic Q C) →* orthogonalGroup Q where
  toFun g := ⟨complementExtension P C hPC g.val,
    quadraticComplementExtension_preserves Q P C hPC horth g⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
    exact complementExtension_sum P C hPC 1 p c
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
    change complementExtension P C hPC (g*h).val ((p:V)+c) =
      complementExtension P C hPC g.val (complementExtension P C hPC h.val ((p:V)+c))
    rw [complementExtension_sum,complementExtension_sum,complementExtension_sum]
    rfl

/-- Every complement symmetry becomes the same symmetry, with its
direction, normalized coefficient and complete action. -/
theorem quadraticComplementExtensionHom_symmetry (v : C)
    (hv : complementQuadratic Q C v ≠ 0) :
    quadraticComplementExtensionHom Q P C hPC horth
      (quadraticSymmetry (complementQuadratic Q C) v hv) =
      quadraticSymmetry Q v.val hv := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
  change complementExtension P C hPC
    (quadraticSymmetry (complementQuadratic Q C) v hv).val ((p:V)+c) = _
  rw [complementExtension_sum]
  change (p:V)+((c:V)+(QuadraticMap.polar Q c v / Q v)•(v:V)) =
    ((p:V)+c)+(QuadraticMap.polar Q ((p:V)+c) v / Q v)•(v:V)
  rw [QuadraticMap.polar_add_left,horth,zero_add,add_assoc]

/-- Whole even words extend to even words in the carrier.
The input is subgroup membership, not a group-generation certificate. -/
theorem quadraticComplementExtensionHom_even :
    quadraticEvenSymmetrySubgroup (complementQuadratic Q C) ≤
      (quadraticEvenSymmetrySubgroup Q).comap (quadraticComplementExtensionHom Q P C hPC horth) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨v,hv,w,hw,rfl⟩
  change quadraticComplementExtensionHom Q P C hPC horth
    (quadraticSymmetry (complementQuadratic Q C) v hv * quadraticSymmetry (complementQuadratic Q C) w hw) ∈ quadraticEvenSymmetrySubgroup Q
  rw [map_mul,quadraticComplementExtensionHom_symmetry,quadraticComplementExtensionHom_symmetry]
  exact quadraticSymmetry_pair_mem Q v.val hv w.val hw

omit [CharP K 2] in
/-- Both summand actions of the quadratic group extension. -/
theorem quadraticComplementExtensionHom_sum
    (g : orthogonalGroup (complementQuadratic Q C)) (p : P) (c : C) :
    (quadraticComplementExtensionHom Q P C hPC horth g).val ((p:V)+c) = (p:V)+g.val c :=
  complementExtension_sum P C hPC g.val p c

end LocalDensityMass.Quadratic
