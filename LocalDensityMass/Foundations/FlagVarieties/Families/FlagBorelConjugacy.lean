import LocalDensityMass.Foundations.FlagVarieties.Families.FlagCandidateQuotientFixed

/-! Milne17.9(b): ambient conjugation, closed Candidate transport and
whole Borel conjugacy in same group. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.InnerConjugation
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]

/-- Regular conjugation by the inverse of a base point. -/
def map (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) : G ⟶ G :=
  (toUnit G ≫ g)⁻¹ * (𝟙 G * (toUnit G ≫ g))

/-- Every Scheme test retains the conjugation word. -/
theorem points (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    (T : Over (NaiveOrthogonal.Base (A := k))) (x : T ⟶ G) :
    x ≫ map G g = (toUnit T ≫ g)⁻¹ * (x * (toUnit T ≫ g)) := by
  simp only [map,MonObj.comp_mul,GrpObj.comp_inv,Category.comp_id,comp_toUnit_assoc]

/-- Both group-map diagrams follow from the whole word. -/
theorem group (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) : IsMonHom (map G g) := by
  apply ProductGroup.isMonHom_of_points
  · intro T
    rw [points]
    group
  · intro T a b
    rw [points,points,points]
    group

/-- Both regular inverse equations use the inverse point. -/
theorem inverse (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) :
    map G g ≫ map G g⁻¹ = 𝟙 G := by
  rw [points]
  unfold map
  simp only [GrpObj.comp_inv]
  group

/-- Ambient Scheme Iso, retaining the two regular maps. -/
def iso (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) : G ≅ G where
  hom := map G g
  inv := map G g⁻¹
  hom_inv_id := inverse G g
  inv_hom_id := by simpa only [inv_inv] using inverse G g⁻¹

/-- Same Candidate object and normal series, with its closed conjugate inclusion. -/
def candidate (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    (B : BorelSubgroup.Candidate G) : BorelSubgroup.Candidate G where
  object := B.object
  group := B.group
  inclusion := B.inclusion ≫ (iso G g).inv
  group_hom := by
    let : IsMonHom (map G g⁻¹) := group G g⁻¹
    exact inferInstanceAs (IsMonHom (B.inclusion ≫ map G g⁻¹))
  closed := by
    let : IsIso (iso G g).inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (iso G g)).inv)
    change IsClosedImmersion (B.inclusion.left ≫ (iso G g).inv.left)
    infer_instance
  affine := B.affine
  smooth := B.smooth
  connected := B.connected
  series := B.series

/-- The factor into same B is a factor into its conjugate enlargement. -/
theorem factor_triangle (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    (M B : BorelSubgroup.Candidate G) (t : M.object ⟶ B.object)
    (ht : t ≫ B.inclusion = (toUnit M.object ≫ g)⁻¹ * (M.inclusion * (toUnit M.object ≫ g))) :
    t ≫ (candidate G g B).inclusion = M.inclusion := by
  have h : t ≫ B.inclusion = M.inclusion ≫ (iso G g).hom := ht.trans (points G g _ _).symm
  change t ≫ (B.inclusion ≫ (iso G g).inv) = M.inclusion
  rw [← Category.assoc,h,Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- The conjugate triangle makes the entire regular factor closed. -/
theorem factor_closed (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    (M B : BorelSubgroup.Candidate G) (t : M.object ⟶ B.object)
    (ht : t ≫ B.inclusion = (toUnit M.object ≫ g)⁻¹ * (M.inclusion * (toUnit M.object ≫ g))) :
    IsClosedImmersion t.left := by
  have h : t ≫ B.inclusion = M.inclusion ≫ (iso G g).hom := ht.trans (points G g _ _).symm
  let : IsIso (iso G g).hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (iso G g)).hom)
  have hc : IsClosedImmersion (t.left ≫ B.inclusion.left) := by
    have hleft : t.left ≫ B.inclusion.left = M.inclusion.left ≫ (iso G g).hom.left :=
      congrArg (fun z => z.left) h
    rw [hleft]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion t.left B.inclusion.left

/-- Maximality gives the reverse group map and both inverse laws. -/
theorem maximal_inverse (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    (M B : BorelSubgroup.Candidate G) (hM : BorelSubgroup.IsMaximal G M)
    (t : M.object ⟶ B.object)
    (ht : t ≫ B.inclusion = (toUnit M.object ≫ g)⁻¹ * (M.inclusion * (toUnit M.object ≫ g))) :
    ∃ r : B.object ⟶ M.object, IsMonHom r ∧
      r ≫ M.inclusion = B.inclusion ≫ (iso G g).inv ∧
      t ≫ r = 𝟙 M.object ∧ r ≫ t = 𝟙 B.object :=
  hM (candidate G g B) t (factor_triangle G g M B t ht)

end LocalDensityMass.InnerConjugation

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
local notation "E" => L.quotientFieldIncidenceGroup D m hm K
local notation "H" => L.quotientFieldAmbientConnectedObject D m hm K
local notation "h0" => L.quotientFieldAmbientConnectedInclusion D m hm K

local notation "B0" => L.quotientFieldBorel D m hm K
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
  L.quotientFieldGraphInputBasis D m hm K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))

/-- Same full E has its whole inner Scheme automorphism. -/
def quotientFieldInnerIso (g : SpecPoint ⟶ E) : E ≅ E := InnerConjugation.iso E g

omit [IsAlgClosed K] in
/-- Both maps are group maps, and every test retains its conjugation word. -/
theorem quotientFieldInnerIso_group_tests (g : SpecPoint ⟶ E) :
    IsMonHom (L.quotientFieldInnerIso D m hm K g).hom ∧
    IsMonHom (L.quotientFieldInnerIso D m hm K g).inv ∧
    ∀ (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ E),
      x ≫ (L.quotientFieldInnerIso D m hm K g).hom =
        (toUnit T ≫ g)⁻¹ * (x * (toUnit T ≫ g)) :=
  ⟨InnerConjugation.group E g,InnerConjugation.group E g⁻¹,InnerConjugation.points E g⟩

/-- Same chosen Borel object and series acquire the closed conjugate inclusion. -/
def quotientFieldBorelConjugateCandidate (g : SpecPoint ⟶ E) : BorelSubgroup.Candidate E :=
  InnerConjugation.candidate E g B0

include bs0

/-- Every Candidate has a closed whole group factor into same chosen Borel. -/
theorem quotientFieldCandidate_conjugate_closed_factor (M : BorelSubgroup.Candidate E) :
    ∃ (g : SpecPoint ⟶ E) (t : M.object ⟶ (B0).object),
      t ≫ (B0).inclusion = (toUnit M.object ≫ g)⁻¹ * (M.inclusion * (toUnit M.object ≫ g)) ∧
      IsMonHom t ∧ IsClosedImmersion t.left ∧
      t ≫ (L.quotientFieldBorelConjugateCandidate D m hm K g).inclusion = M.inclusion := by
  obtain ⟨g,t,ht,hgroup,_⟩ := L.quotientFieldCandidateQuotient_conjugate_group_factor D m hm K bs0 M
  exact ⟨g,t,ht,hgroup,InnerConjugation.factor_closed E g M B0 t ht,
    InnerConjugation.factor_triangle E g M B0 t ht⟩

/-- A maximal Candidate has a group Iso to same chosen Borel with both E triangles. -/
theorem quotientFieldBorel_conjugacy (M : BorelSubgroup.Candidate E)
    (hM : BorelSubgroup.IsMaximal E M) :
    ∃ (g : SpecPoint ⟶ E) (e : M.object ≅ (B0).object),
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ (B0).inclusion = M.inclusion ≫ (L.quotientFieldInnerIso D m hm K g).hom ∧
      e.inv ≫ M.inclusion = (B0).inclusion ≫ (L.quotientFieldInnerIso D m hm K g).inv := by
  obtain ⟨g,t,ht,hgroup,_⟩ := L.quotientFieldCandidateQuotient_conjugate_group_factor D m hm K bs0 M
  obtain ⟨r,hr,hrtriangle,htr,hrt⟩ := InnerConjugation.maximal_inverse E g M B0 hM t ht
  exact ⟨g,⟨t,r,htr,hrt⟩,hgroup,hr,ht.trans (InnerConjugation.points E g _ _).symm,hrtriangle⟩

/-- Every Scheme test has the same whole conjugacy and both inverse laws, without reducedness. -/
theorem quotientFieldBorel_conjugacy_tests (M : BorelSubgroup.Candidate E)
    (hM : BorelSubgroup.IsMaximal E M) :
    ∃ (g : SpecPoint ⟶ E) (e : M.object ≅ (B0).object), IsMonHom e.hom ∧ IsMonHom e.inv ∧
      ∀ (T : Over (NaiveOrthogonal.Base (A := K))),
        (∀ x : T ⟶ M.object, (x ≫ e.hom) ≫ e.inv = x ∧
          (x ≫ e.hom) ≫ (B0).inclusion = (toUnit T ≫ g)⁻¹ * ((x ≫ M.inclusion) * (toUnit T ≫ g))) ∧
        (∀ y : T ⟶ (B0).object, (y ≫ e.inv) ≫ e.hom = y ∧
          (y ≫ e.inv) ≫ M.inclusion = (toUnit T ≫ g) * ((y ≫ (B0).inclusion) * (toUnit T ≫ g)⁻¹)) := by
  obtain ⟨g,e,hgroup,hinv,hf,hr⟩ := L.quotientFieldBorel_conjugacy D m hm K bs0 M hM
  refine ⟨g,e,hgroup,hinv,?_⟩
  intro T
  constructor
  · intro x
    refine ⟨by simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id],?_⟩
    rw [Category.assoc,hf,← Category.assoc]
    exact InnerConjugation.points E g T (x ≫ M.inclusion)
  · intro y
    refine ⟨by simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id],?_⟩
    rw [Category.assoc,hr,← Category.assoc]
    have h := InnerConjugation.points E g⁻¹ T (y ≫ (B0).inclusion)
    simpa only [quotientFieldInnerIso,InnerConjugation.iso,GrpObj.comp_inv,inv_inv] using h

/-- ANY TWO maximal Candidates are whole conjugate by one point of same E. -/
theorem quotientFieldBorels_pairwise_conjugate
    (M N : BorelSubgroup.Candidate E)
    (hM : BorelSubgroup.IsMaximal E M) (hN : BorelSubgroup.IsMaximal E N) :
    ∃ (g : SpecPoint ⟶ E) (e : M.object ≅ N.object),
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ N.inclusion = (toUnit M.object ≫ g)⁻¹ * (M.inclusion * (toUnit M.object ≫ g)) := by
  obtain ⟨gM,eM,hmf,hmi,hmt,_⟩ := L.quotientFieldBorel_conjugacy D m hm K bs0 M hM
  obtain ⟨gN,eN,hnf,hni,_,hn⟩ := L.quotientFieldBorel_conjugacy D m hm K bs0 N hN
  let : IsMonHom eM.hom := hmf
  let : IsMonHom eM.inv := hmi
  let : IsMonHom eN.hom := hnf
  let : IsMonHom eN.inv := hni
  refine ⟨gM * gN⁻¹,eM.trans eN.symm,inferInstanceAs (IsMonHom (eM.hom ≫ eN.inv)),
    inferInstanceAs (IsMonHom (eN.hom ≫ eM.inv)),?_⟩
  change (eM.hom ≫ eN.inv) ≫ N.inclusion = _
  rw [Category.assoc,hn,← Category.assoc]
  have h := InnerConjugation.points E gN⁻¹ M.object (eM.hom ≫ (B0).inclusion)
  change (eM.hom ≫ (B0).inclusion) ≫ InnerConjugation.map E gN⁻¹ = _
  rw [h,hmt]
  change (toUnit M.object ≫ gN⁻¹)⁻¹ *
    ((M.inclusion ≫ InnerConjugation.map E gM) * (toUnit M.object ≫ gN⁻¹)) = _
  rw [InnerConjugation.points]
  simp only [MonObj.comp_mul,GrpObj.comp_inv]
  group

end LocalDensityMass.BasedLattice
