import LocalDensityMass.Foundations.GroupSchemes.LeadingGlobalSeries

/-! Labels on adjacent stages of the finite series of character intersections.
A step repeats a stage, changes height, or cuts by a character. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular.Preimage.LeadingGlobal
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
local instance labelsUTGroup : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n
variable (f : G ⟶ Unitriangular.object k n) [IsMonHom f]

/-- The pair is a repeated whole node, a height comparison, or a cut.
The equalities retain the entire Stage records. -/
def Label (A B : WholeCharacterIntersection.Stage G) : Prop :=
  A = B ∨
  (∃ d : ℕ, A = stage f (d+1) [] ∧ B = stage f d (LeadingIntersection.indices n d)) ∨
  ∃ (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}),
    A = stage f d (a::cs) ∧ B = stage f d cs

private theorem label_height (d : ℕ) :
    Label f (stage f (d+1) []) (stage f d (LeadingIntersection.indices n d)) :=
  Or.inr (Or.inl ⟨d,rfl,rfl⟩)

private theorem label_cut (d : ℕ)
    (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) :
    Label f (stage f d (a::cs)) (stage f d cs) :=
  Or.inr (Or.inr ⟨d,cs,a,rfl,rfl⟩)

private theorem block_labels (d : ℕ)
    (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (rest : List (WholeCharacterIntersection.Stage G))
    (hrest : (stage f d [] :: rest).IsChain (Label f)) :
    (block f d cs ++ (stage f d [] :: rest)).IsChain (Label f) := by
  induction cs with
  | nil =>
    change (stage f d [] :: stage f d [] :: rest).IsChain (Label f)
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,hrest⟩
  | cons a cs ih =>
    cases cs with
    | nil => exact List.isChain_cons_cons.mpr ⟨label_cut f d [] a,ih⟩
    | cons b bs => exact List.isChain_cons_cons.mpr ⟨label_cut f d (b::bs) a,ih⟩

private theorem series_labels (r : ℕ) : (series f r).IsChain (Label f) := by
  induction r with
  | zero => exact List.isChain_singleton _
  | succ r ih =>
    obtain ⟨rest,hr⟩ := series_head f r
    rw [hr] at ih
    have hb := block_labels f r (LeadingIntersection.indices n r) rest ih
    change (stage f (r+1) [] :: (block f r (LeadingIntersection.indices n r) ++ series f r)).IsChain (Label f)
    rw [hr]
    cases hc : LeadingIntersection.indices n r with
    | nil =>
      rw [hc] at hb
      exact List.isChain_cons_cons.mpr ⟨by simpa only [hc] using label_height f r,hb⟩
    | cons a cs =>
      rw [hc] at hb
      exact List.isChain_cons_cons.mpr ⟨by simpa only [hc] using label_height f r,hb⟩

/-- Every adjacent pair has an label.
This classifies the same indexed nodes. It does not identify an arbitrary Ga witness. -/
theorem node_label (r i : ℕ) (hi : i+1 < (series f r).length) :
    Label f (node f r ⟨i,by omega⟩) (node f r ⟨i+1,hi⟩) :=
  (List.isChain_iff_getElem.mp (series_labels f r)) i hi
end LocalDensityMass.Unitriangular.Preimage.LeadingGlobal
