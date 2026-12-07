import LocalDensityMass.Foundations.GroupSchemes.LeadingDepthIntersection

/-! One finite indexed series of the whole leading-coordinate cuts.
Height changes use the completeIso, not an identification of ideals. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.Unitriangular.Preimage.LeadingGlobal
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
local instance globalUTGroup : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n
local instance globalGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (f : G ⟶ Unitriangular.object k n) [IsMonHom f]
local instance globalDepthGroup (d : ℕ) : GrpObj (Depth.object k n d) := Depth.groupObject k n d
local instance globalDepthHom (d : ℕ) : IsMonHom (Depth.inclusion k n d) := Depth.inclusion_isMonHom k n d
local instance globalDepthClosed (d : ℕ) : IsClosedImmersion (Depth.inclusion k n d).left := Depth.inclusion_closed k n d
local instance globalDepthMono (d : ℕ) : Mono (Depth.inclusion k n d) := Over.mono_of_mono_left _
local instance globalPreimageGroup (d : ℕ) : GrpObj (Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Depth.inclusion k n d)
local instance globalPreimageHom (d : ℕ) : IsMonHom (Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Depth.inclusion k n d)
local instance globalPreimageClosed (d : ℕ) : IsClosedImmersion (Preimage.inclusion (k := k) f d).left := ClosedGroupPreimage.fst_closed f (Depth.inclusion k n d)

/-- The OLD whole intersection, with its composite inclusion into G. -/
def stage (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) :
    WholeCharacterIntersection.Stage G := by
  let J := LeadingIntersection.stage f d cs
  letI := J.group
  letI := J.isMonHom
  letI := J.closed
  exact ⟨J.object,J.group,J.inclusion ≫ Preimage.inclusion (k := k) f d,
    inferInstance,inferInstanceAs (IsClosedImmersion (J.inclusion.left ≫ (Preimage.inclusion (k := k) f d).left))⟩

/-- A closed group arrow is either an Iso comparison or a Ga-kernel square. -/
def linked (A B : WholeCharacterIntersection.Stage G) : Prop :=
  let := A.group
  letI := B.group
  ∃ p : A.object ⟶ B.object, IsMonHom p ∧ IsClosedImmersion p.left ∧
    p ≫ B.inclusion=A.inclusion ∧
    (IsIso p ∨ ∃ χ : B.object ⟶ AdditiveGroupScheme.object k,
      IsMonHom χ ∧ IsPullback p (toUnit _) χ η[AdditiveGroupScheme.object k])

/-- This finite height block runs from its complete cut back to the OLD depth stage. -/
def block (d : ℕ) : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)} →
    List (WholeCharacterIntersection.Stage G)
  | [] => [stage f d []]
  | a::cs => stage f d (a::cs) :: block d cs

/-- All heights form ONE finite list. Consecutive repeated endpoints are Iso steps. -/
def series : ℕ → List (WholeCharacterIntersection.Stage G)
  | 0 => [stage f 0 []]
  | r+1 => stage f (r+1) [] :: (block f r (LeadingIntersection.indices n r) ++ series r)

/-- The finite list supplies a single ordinary Fin index for every whole stage. -/
def node (r : ℕ) (i : Fin (series f r).length) : WholeCharacterIntersection.Stage G :=
  (series f r)[i.val]

theorem linked_refl (A : WholeCharacterIntersection.Stage G) : linked A A := by
  let := A.group
  refine ⟨𝟙 _,inferInstance,?_,Category.id_comp _,Or.inl inferInstance⟩
  exact inferInstanceAs (IsClosedImmersion (𝟙 A.object.left))

/-- Each coordinate arrow is the same kernel projection and square. -/
theorem linked_cut (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) :
    linked (stage f d (a::cs)) (stage f d cs) := by
  dsimp only [linked]
  let J := LeadingIntersection.stage f d cs
  let χ := LeadingIntersection.character f d a
  let := J.group
  let := (WholeCharacterIntersection.cut J χ).group
  obtain ⟨hg,hc,hp⟩ := LeadingIntersection.step_geometry f d cs a
  refine ⟨WholeCharacterIntersection.projection J χ,hg,hc,?_,Or.inr ⟨J.inclusion ≫ χ.val,?_,hp⟩⟩
  · change (WholeCharacterIntersection.projection J χ ≫ J.inclusion) ≫ _ = _
    rfl
  · let hJ : IsMonHom J.inclusion := J.isMonHom
    let hχ : IsMonHom χ.val := χ.property
    exact @CategoryTheory.instIsMonHomComp _ _ _ _ _ _ _ _ _ J.inclusion χ.val hJ hχ

/-- The height comparison is the OLD completeIso hom, with its triangle. -/
theorem linked_height (d : ℕ) :
    linked (stage f (d+1) []) (stage f d (LeadingIntersection.indices n d)) := by
  dsimp only [linked]
  let := (LeadingIntersection.stage f d (LeadingIntersection.indices n d)).group
  let e := LeadingIntersection.completeIso f d
  let : IsIso e.hom := ⟨⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩
  refine ⟨e.hom,(LeadingIntersection.completeIso_group f d).1,?_,
    (LeadingIntersection.completeIso_triangles f d).1,Or.inl (show IsIso e.hom from ⟨⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩)⟩
  exact inferInstanceAs (IsClosedImmersion e.hom.left)

/-- Appending a height block retains every coordinate step and the endpoint Iso. -/
theorem block_chain (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (rest : List (WholeCharacterIntersection.Stage G))
    (hrest : (stage f d [] :: rest).IsChain linked) :
    (block f d cs ++ (stage f d [] :: rest)).IsChain linked := by
  induction cs with
  | nil =>
    change (stage f d [] :: stage f d [] :: rest).IsChain linked
    exact List.isChain_cons_cons.mpr ⟨linked_refl _,hrest⟩
  | cons a cs ih =>
    cases cs with
    | nil =>
      exact List.isChain_cons_cons.mpr ⟨linked_cut f d [] a,ih⟩
    | cons b bs =>
      exact List.isChain_cons_cons.mpr ⟨linked_cut f d (b::bs) a,ih⟩

/-- The first member is literally the depth-r pullback. -/
theorem series_head (r : ℕ) : ∃ rest, series f r=stage f r [] :: rest := by
  cases r <;> exact ⟨_,rfl⟩

/-- All adjacent arrows in the ONE global finite list have their group geometry. -/
theorem series_chain (r : ℕ) : (series f r).IsChain linked := by
  induction r with
  | zero => exact List.isChain_singleton _
  | succ r ih =>
    obtain ⟨rest,hr⟩ := series_head f r
    rw [hr] at ih
    have hb := block_chain f r (LeadingIntersection.indices n r) rest ih
    change (stage f (r+1) [] :: (block f r (LeadingIntersection.indices n r) ++ series f r)).IsChain linked
    rw [hr]
    cases hc : LeadingIntersection.indices n r with
    | nil =>
      rw [hc] at hb
      exact List.isChain_cons_cons.mpr ⟨by simpa only [hc] using linked_height f r,hb⟩
    | cons a cs =>
      rw [hc] at hb
      exact List.isChain_cons_cons.mpr ⟨by simpa only [hc] using linked_height f r,hb⟩

/-- The other end is literally the first depth stage, without a point replacement. -/
theorem series_last (r : ℕ) : ∃ pre, series f r=pre ++ [stage f 0 []] := by
  induction r with
  | zero => exact ⟨[],rfl⟩
  | succ r ih =>
    obtain ⟨pre,hpre⟩ := ih
    refine ⟨stage f (r+1) [] :: (block f r (LeadingIntersection.indices n r) ++ pre),?_⟩
    simp only [series,hpre,List.cons_append,List.append_assoc]

/-- Every global stage is an unchanged finite leading intersection at a height. -/
theorem series_member (r : ℕ) (A : WholeCharacterIntersection.Stage G) (hA : A ∈ series f r) :
    ∃ d ≤ r, ∃ cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}, A=stage f d cs := by
  have hb : ∀ d (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}),
      ∀ B ∈ block f d cs, ∃ bs, B=stage f d bs := by
    intro d cs
    induction cs with
    | nil => intro B hB; exact ⟨[],List.mem_singleton.mp hB⟩
    | cons a cs ih =>
      intro B hB
      rcases List.mem_cons.mp hB with h | h
      · exact ⟨a::cs,h⟩
      · exact ih B h
  induction r with
  | zero => exact ⟨0,le_rfl,[],List.mem_singleton.mp hA⟩
  | succ r ih =>
    rcases List.mem_cons.mp hA with h | h
    · exact ⟨r+1,le_rfl,[],h⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨cs,hcs⟩ := hb r _ A h
        exact ⟨r,by omega,cs,hcs⟩
      · obtain ⟨d,hd,cs,hcs⟩ := ih h
        exact ⟨d,by omega,cs,hcs⟩

/-- A Fin successor retains a closed group arrow and its square or Iso. -/
theorem node_successor (r i : ℕ) (hi : i+1 < (series f r).length) :
    linked (node f r ⟨i,by omega⟩) (node f r ⟨i+1,hi⟩) := by
  exact (List.isChain_iff_getElem.mp (series_chain f r)) i hi

/-- All-test triviality is measured on the whole representing scheme itself. -/
def trivial (A : WholeCharacterIntersection.Stage G) : Prop :=
  letI := A.group
  (𝟙 A.object : A.object ⟶ A.object)=1

theorem trivial_iff (A : WholeCharacterIntersection.Stage G) :
    trivial A ↔ (letI := A.group; ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ A.object), x=1) := by
  let := A.group
  constructor
  · intro h X x
    change (𝟙 A.object : A.object ⟶ A.object)=1 at h
    calc x = x ≫ 𝟙 A.object := (Category.comp_id x).symm
         _ = x ≫ 1 := congrArg (fun a => x ≫ a) h
         _ = 1 := MonObj.comp_one _
  · intro h
    exact h _ (𝟙 _)

/-- An Iso cannot be the first transition from the trivial whole scheme. -/
theorem linked_nontrivial {A B : WholeCharacterIntersection.Stage G}
    (h : linked A B) (hA : trivial A) (hB : ¬trivial B) :
    letI := A.group
    letI := B.group
    ∃ (p : A.object ⟶ B.object) (χ : B.object ⟶ AdditiveGroupScheme.object k),
      IsMonHom p ∧ IsClosedImmersion p.left ∧ p ≫ B.inclusion=A.inclusion ∧
      IsMonHom χ ∧ IsPullback p (toUnit _) χ η[AdditiveGroupScheme.object k] := by
  let := A.group
  let := B.group
  obtain ⟨p,hp,hc,ht,hi | ⟨χ,hχ,hs⟩⟩ := h
  · let := hp
    let := hi
    exfalso
    apply hB
    change (𝟙 B.object : B.object ⟶ B.object)=1
    apply (cancel_epi p).mp
    rw [Category.comp_id,MonObj.comp_one]
    have hzero := congrArg (fun a => a ≫ p) hA
    simpa only [Category.id_comp,MonObj.one_comp] using hzero
  · exact ⟨p,χ,hp,hc,ht,hχ,hs⟩

/-- The list is never empty, even for rank zero. -/
theorem series_nonempty (r : ℕ) : (series f r).length>0 := by
  obtain ⟨rest,hr⟩ := series_head f r
  simp only [hr,List.length_cons]
  omega

/-- The first indexed stage is literally the terminal depth pullback. -/
theorem node_zero (r : ℕ) : node f r ⟨0,series_nonempty f r⟩=stage f r [] := by
  obtain ⟨rest,hr⟩ := series_head f r
  simp only [node,hr,List.getElem_cons_zero]

/-- Every indexed object is an OLD finite intersection at a bounded height. -/
theorem node_member (r : ℕ) (i : Fin (series f r).length) :
    ∃ d ≤ r, ∃ cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}, node f r i=stage f d cs :=
  series_member f r _ (List.getElem_mem _)

/-- If the first whole stage is trivial and the last is not, choose the first
nontrivial whole stage. No field-valued point test occurs. -/
theorem first_nontrivial (r : ℕ) (hfirst : trivial (stage f r []))
    (hlast : ¬trivial (stage f 0 [])) :
    ∃ (i : ℕ) (hi : i+1 < (series f r).length),
      trivial (node f r ⟨i,by omega⟩) ∧ ¬trivial (node f r ⟨i+1,hi⟩) ∧
      linked (node f r ⟨i,by omega⟩) (node f r ⟨i+1,hi⟩) := by
  classical
  have hex : ∃ j, ∃ hj : j < (series f r).length, ¬trivial (node f r ⟨j,hj⟩) := by
    obtain ⟨pre,hpre⟩ := series_last f r
    refine ⟨pre.length,by simp only [hpre,List.length_append,List.length_singleton]; omega,?_⟩
    simpa [node,hpre] using hlast
  let m := Nat.find hex
  obtain ⟨hm,hnt⟩ := Nat.find_spec hex
  have hpos : 0<m := by
    by_contra h
    have he : m=0 := by omega
    apply hnt
    simpa only [show Nat.find hex=0 from he,node_zero] using hfirst
  refine ⟨m-1,by omega,?_,?_,node_successor f r (m-1) (by omega)⟩
  · by_contra hn
    exact Nat.find_min hex (show m-1<m by omega) ⟨by omega,hn⟩
  · simpa only [show m-1+1=m by omega] using hnt

/-- A literal regular arrow at each ordinary finite successor index. -/
def arrow (r i : ℕ) (hi : i+1 < (series f r).length) :
    (node f r ⟨i,by omega⟩).object ⟶ (node f r ⟨i+1,hi⟩).object :=
  Classical.choose (node_successor f r i hi)

/-- The selected regular arrow retains the whole inclusion triangle. -/
theorem arrow_triangle (r i : ℕ) (hi : i+1 < (series f r).length) :
    arrow f r i hi ≫ (node f r ⟨i+1,hi⟩).inclusion=(node f r ⟨i,by omega⟩).inclusion :=
  (Classical.choose_spec (node_successor f r i hi)).2.2.1

/-- Its group, closedness and Ga-kernel/Iso alternatives are proofs. -/
theorem arrow_geometry (r i : ℕ) (hi : i+1 < (series f r).length) :
    letI := (node f r ⟨i,by omega⟩).group
    letI := (node f r ⟨i+1,hi⟩).group
    IsMonHom (arrow f r i hi) ∧ IsClosedImmersion (arrow f r i hi).left ∧
      (IsIso (arrow f r i hi) ∨ ∃ χ : (node f r ⟨i+1,hi⟩).object ⟶ AdditiveGroupScheme.object k,
        IsMonHom χ ∧ IsPullback (arrow f r i hi) (toUnit _) χ η[AdditiveGroupScheme.object k]) := by
  obtain ⟨hg,hc,ht,hs⟩ := Classical.choose_spec (node_successor f r i hi)
  exact ⟨hg,hc,hs⟩

end LocalDensityMass.Unitriangular.Preimage.LeadingGlobal

namespace LocalDensityMass.TriangularLeadingGlobal
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]
local instance globalAmbientKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance globalAmbientKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance globalAmbientUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
local instance globalAmbientDepthGroup (d : ℕ) : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance globalAmbientDepthHom (d : ℕ) : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance globalAmbientDepthClosed (d : ℕ) : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance globalAmbientDepthMono (d : ℕ) : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance globalAmbientPreimageGroup (d : ℕ) : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance globalAmbientPreimageHom (d : ℕ) : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)

include ht hf in
/-- Every globally indexed stage has normal range in the ambient group. -/
theorem node_normal (r : ℕ) (i : Fin (Unitriangular.Preimage.LeadingGlobal.series f r).length)
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    let J := Unitriangular.Preimage.LeadingGlobal.node f r i
    letI := J.group
    letI := J.isMonHom
    (GroupSchemeKernel.pointHom (J.inclusion ≫ GroupSchemeKernel.inclusion (k := k) q) X).range.Normal := by
  have hall : ∀ J : WholeCharacterIntersection.Stage (GroupSchemeKernel.object (k := k) q),
      J ∈ Unitriangular.Preimage.LeadingGlobal.series f r →
      (letI := J.group; letI := J.isMonHom;
       (GroupSchemeKernel.pointHom (J.inclusion ≫ GroupSchemeKernel.inclusion (k := k) q) X).range.Normal) := by
    intro J hJ
    obtain ⟨d,hd,cs,rfl⟩ := Unitriangular.Preimage.LeadingGlobal.series_member f r J hJ
    convert TriangularLeadingIntersection.ambient_normal q b c ρ ht f hf d cs X using 1
    ext z
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,?_⟩
      change y ≫ ((Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion ≫
        (Unitriangular.Preimage.inclusion f d ≫ GroupSchemeKernel.inclusion q))=z
      change y ≫ (((Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion ≫
        Unitriangular.Preimage.inclusion f d) ≫ GroupSchemeKernel.inclusion q)=z at hy
      have ha := congrArg (fun a => y ≫ a) (Category.assoc
        (Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion
        (Unitriangular.Preimage.inclusion f d) (GroupSchemeKernel.inclusion q))
      exact ha.symm.trans hy
    · rintro ⟨y,hy⟩
      refine ⟨y,?_⟩
      change y ≫ (((Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion ≫
        Unitriangular.Preimage.inclusion f d) ≫ GroupSchemeKernel.inclusion q)=z
      change y ≫ ((Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion ≫
        (Unitriangular.Preimage.inclusion f d ≫ GroupSchemeKernel.inclusion q))=z at hy
      have ha := congrArg (fun a => y ≫ a) (Category.assoc
        (Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion
        (Unitriangular.Preimage.inclusion f d) (GroupSchemeKernel.inclusion q))
      exact ha.trans hy

  exact hall _ (List.getElem_mem _)

/-- The OLD faithful terminal theorem makes the first whole global stage trivial. -/
theorem first_trivial [Mono f] :
    Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.stage f N []) := by
  exact TriangularKernelDepth.terminal_tests q f _ (𝟙 _)

/-- The other endpoint receives every kernel map uniquely. -/
theorem whole_endpoint (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ GroupSchemeKernel.object (k := k) q) :
    ∃! y : X ⟶ (Unitriangular.Preimage.LeadingGlobal.stage f 0 []).object,
      y ≫ (Unitriangular.Preimage.LeadingGlobal.stage f 0 []).inclusion=x :=
  TriangularKernelDepth.initial_lifts q f X x


/-- Select a whole nontrivial layer when the kernel itself is nontrivial. -/
theorem last_nontrivial [Mono f]
    (hK : (𝟙 (GroupSchemeKernel.object (k := k) q) : GroupSchemeKernel.object (k := k) q ⟶ GroupSchemeKernel.object (k := k) q) ≠ 1) :
    ∃ (i : ℕ) (hi : i+1 < (Unitriangular.Preimage.LeadingGlobal.series f N).length),
      Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩) ∧
      ¬Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩) ∧
      Unitriangular.Preimage.LeadingGlobal.linked (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩)
        (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩) := by
  apply Unitriangular.Preimage.LeadingGlobal.first_nontrivial f N (first_trivial q f)
  intro h
  obtain ⟨y,hy,_⟩ := whole_endpoint q f _ (𝟙 _)
  let := (Unitriangular.Preimage.LeadingGlobal.stage f 0 []).group
  let := (Unitriangular.Preimage.LeadingGlobal.stage f 0 []).isMonHom
  have hz := (Unitriangular.Preimage.LeadingGlobal.trivial_iff _).mp h _ y
  apply hK
  rw [hz,MonObj.one_comp] at hy
  exact hy.symm

end LocalDensityMass.TriangularLeadingGlobal
