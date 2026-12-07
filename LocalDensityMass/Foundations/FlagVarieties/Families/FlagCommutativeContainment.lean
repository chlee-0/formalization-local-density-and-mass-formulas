import LocalDensityMass.Foundations.FlagVarieties.Families.FlagBorelConjugacy

/-! Milne17.10 first reduction: commutative closed subgroups have
whole closed conjugate factors into same chosen Borel. No torus is manufactured. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupLikeCoordinates
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  {I : Type u} (c : Basis I k R)
  (hΔ : ∀ i, AffineEtaleReduction.comultiplication (A := k) R (c i) = c i ⊗ₜ[k] c i)

include c hΔ

/-- Group-like coordinates force commutation on every scalar algebra. -/
theorem affine_points_comm (T : Type u) [CommRing T] [Algebra k T]
    (p q : AffineEtaleReduction.affine (A := k) T ⟶ AffineEtaleReduction.affine (A := k) R) :
    p*q = q*p := by
  apply (AffineEtaleReduction.coordinatesEquiv R).injective
  change AffineEtaleReduction.coordinates R (p*q) = AffineEtaleReduction.coordinates R (q*p)
  rw [AffineEtaleReduction.coordinates_mul,AffineEtaleReduction.coordinates_mul]
  apply AlgHom.toLinearMap_injective
  apply c.ext
  intro i
  change (Algebra.TensorProduct.lift (AffineEtaleReduction.coordinates R p) (AffineEtaleReduction.coordinates R q)
    (fun _ _ => Commute.all _ _)) (AffineEtaleReduction.comultiplication (A := k) R (c i)) =
    (Algebra.TensorProduct.lift (AffineEtaleReduction.coordinates R q) (AffineEtaleReduction.coordinates R p)
    (fun _ _ => Commute.all _ _)) (AffineEtaleReduction.comultiplication (A := k) R (c i))
  rw [hΔ]
  simp only [Algebra.TensorProduct.lift_tmul]
  exact mul_comm _ _

/-- Affine test detection gives whole commutation on arbitrary Schemes. -/
theorem points_comm (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ AffineEtaleReduction.affine (A := k) R) : p*q = q*p := by
  apply AffineSchemeTest.hom_ext
  intro T _ _ a
  simpa only [MonObj.comp_mul] using affine_points_comm R c hΔ T (a ≫ p) (a ≫ q)

/-- Both whole multiplication diagrams, without a supplied commutativity certificate. -/
theorem commutative : IsCommMonObj (AffineEtaleReduction.affine (A := k) R) :=
  (isCommMonObj_iff_isMulCommutative _).mpr (fun X => ⟨⟨points_comm R c hΔ X⟩⟩)

variable (C : Over (NaiveOrthogonal.Base (A := k))) [GrpObj C] [IsAffine C.left]

omit R c hΔ in
/-- The Gamma-Spec group Iso transports coordinate commutativity to same C. -/
theorem global_commutative {J : Type u} (d : Basis J k (NaiveOrthogonal.globalRing C))
    (hd : letI := AffineFieldFlat.coordinateGroup C
      ∀ j, AffineEtaleReduction.comultiplication (A := k) (NaiveOrthogonal.globalRing C) (d j) = d j ⊗ₜ[k] d j) :
    IsCommMonObj C := by
  let := AffineFieldFlat.coordinateGroup C
  letI := commutative (NaiveOrthogonal.globalRing C) d hd
  let : IsMonHom (ComponentAffine.globalIso C).hom := CategoryTheory.isMonHom_ofIso _
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (cancel_mono (ComponentAffine.globalIso C).hom).mp
  rw [MonObj.mul_comp,MonObj.mul_comp,mul_comm]

end LocalDensityMass.GroupLikeCoordinates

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


include bs0
variable {C : Over (NaiveOrthogonal.Base (A := K))} [GrpObj C] [IsAffine C.left]
  [Smooth C.hom] [ConnectedSpace C.left]
  (j : C ⟶ L.quotientFieldIncidenceGroup D m hm K) [IsMonHom j] [IsClosedImmersion j.left]

/-- A commutative smooth connected closed subgroup has a whole CLOSED
conjugate factor into same chosen Borel, through an maximal overgroup. -/
theorem quotientFieldCommutativeSubgroup_conjugate_into_borel [IsCommMonObj C] :
    ∃ (g : SpecPoint ⟶ E) (t : C ⟶ (B0).object),
      IsMonHom t ∧ IsClosedImmersion t.left ∧
      t ≫ (B0).inclusion = (toUnit C ≫ g)⁻¹ * (j * (toUnit C ≫ g)) ∧
      t ≫ (L.quotientFieldBorelConjugateCandidate D m hm K g).inclusion = j := by
  obtain ⟨M,hM,i,hi,hij⟩ := L.quotientFieldBorel_containing_commutative D m hm K j
  let : IsMonHom i := hi
  have hiM : IsClosedImmersion (i.left ≫ M.inclusion.left) := by
    have hleft : i.left ≫ M.inclusion.left = j.left := congrArg (fun z => z.left) hij
    rw [hleft]
    infer_instance
  let : IsClosedImmersion i.left := IsClosedImmersion.of_comp_isClosedImmersion i.left M.inclusion.left
  obtain ⟨g,e,he,_,hf,_⟩ := L.quotientFieldBorel_conjugacy D m hm K bs0 M hM
  let : IsMonHom e.hom := he
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e).hom)
  have ht : (i ≫ e.hom) ≫ (B0).inclusion = j ≫ (L.quotientFieldInnerIso D m hm K g).hom := by
    rw [Category.assoc,hf,← Category.assoc,hij]
  refine ⟨g,i ≫ e.hom,inferInstance,inferInstanceAs (IsClosedImmersion (i.left ≫ e.hom.left)),
    ht.trans (InnerConjugation.points E g _ _),?_⟩
  change (i ≫ e.hom) ≫ ((B0).inclusion ≫ (L.quotientFieldInnerIso D m hm K g).inv) = j
  rw [← Category.assoc,ht,Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- Every Scheme sees the same factor and both inclusion equations. -/
theorem quotientFieldCommutativeSubgroup_conjugate_tests [IsCommMonObj C] :
    ∃ (g : SpecPoint ⟶ E) (t : C ⟶ (B0).object), IsMonHom t ∧ IsClosedImmersion t.left ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ C),
        (p ≫ t) ≫ (B0).inclusion = (toUnit X ≫ g)⁻¹ * ((p ≫ j) * (toUnit X ≫ g)) ∧
        (p ≫ t) ≫ (L.quotientFieldBorelConjugateCandidate D m hm K g).inclusion = p ≫ j := by
  obtain ⟨g,t,hgroup,hclosed,ht,hj⟩ := L.quotientFieldCommutativeSubgroup_conjugate_into_borel D m hm K bs0 j
  refine ⟨g,t,hgroup,hclosed,?_⟩
  intro X p
  constructor
  · rw [Category.assoc,ht,MonObj.comp_mul,GrpObj.comp_inv,MonObj.comp_mul]
    simp only [← Category.assoc,comp_toUnit]
  · exact (Category.assoc _ _ _).trans (congrArg (fun z => p ≫ z) hj)

/-- Two commutative subgroups each conjugate into same chosen Borel.
The two points are independent. One common conjugating point is not asserted. -/
theorem quotientFieldCommutativeSubgroups_common_borel [IsCommMonObj C]
    {C' : Over (NaiveOrthogonal.Base (A := K))} [GrpObj C'] [IsAffine C'.left]
    [Smooth C'.hom] [ConnectedSpace C'.left] [IsCommMonObj C']
    (j' : C' ⟶ E) [IsMonHom j'] [IsClosedImmersion j'.left] :
    ∃ (g g' : SpecPoint ⟶ E) (t : C ⟶ (B0).object) (t' : C' ⟶ (B0).object),
      IsMonHom t ∧ IsClosedImmersion t.left ∧ IsMonHom t' ∧ IsClosedImmersion t'.left ∧
      t ≫ (B0).inclusion = (toUnit C ≫ g)⁻¹ * (j * (toUnit C ≫ g)) ∧
      t' ≫ (B0).inclusion = (toUnit C' ≫ g')⁻¹ * (j' * (toUnit C' ≫ g')) := by
  obtain ⟨g,t,hg,hc,ht,_⟩ := L.quotientFieldCommutativeSubgroup_conjugate_into_borel D m hm K bs0 j
  obtain ⟨g',t',hg',hc',ht',_⟩ := L.quotientFieldCommutativeSubgroup_conjugate_into_borel D m hm K bs0 j'
  exact ⟨g,g',t,t',hg,hc,hg',hc',ht,ht'⟩

/-- Group-like coordinates supply whole commutativity internally.
Smooth connected geometry of the subgroup remains explicit. -/
theorem quotientFieldDiagonalizableSubgroup_conjugate_into_borel
    {I : Type u} (c : Basis I K (NaiveOrthogonal.globalRing C))
    (hc : letI := AffineFieldFlat.coordinateGroup C
      ∀ i, AffineEtaleReduction.comultiplication (A := K) (NaiveOrthogonal.globalRing C) (c i) = c i ⊗ₜ[K] c i) :
    ∃ (g : SpecPoint ⟶ E) (t : C ⟶ (B0).object), IsMonHom t ∧ IsClosedImmersion t.left ∧
      t ≫ (B0).inclusion = (toUnit C ≫ g)⁻¹ * (j * (toUnit C ≫ g)) ∧
      t ≫ (L.quotientFieldBorelConjugateCandidate D m hm K g).inclusion = j := by
  let := GroupLikeCoordinates.global_commutative C c hc
  exact L.quotientFieldCommutativeSubgroup_conjugate_into_borel D m hm K bs0 j

/-- Two diagonalizable subgroups have whole closed conjugate factors
into same chosen Borel, without supplying commutativity or any Borel overgroup. -/
theorem quotientFieldDiagonalizableSubgroups_common_borel
    {I : Type u} (c : Basis I K (NaiveOrthogonal.globalRing C))
    (hc : letI := AffineFieldFlat.coordinateGroup C
      ∀ i, AffineEtaleReduction.comultiplication (A := K) (NaiveOrthogonal.globalRing C) (c i) = c i ⊗ₜ[K] c i)
    {C' : Over (NaiveOrthogonal.Base (A := K))} [GrpObj C'] [IsAffine C'.left]
    [Smooth C'.hom] [ConnectedSpace C'.left]
    (j' : C' ⟶ E) [IsMonHom j'] [IsClosedImmersion j'.left]
    {I' : Type u} (c' : Basis I' K (NaiveOrthogonal.globalRing C'))
    (hc' : letI := AffineFieldFlat.coordinateGroup C'
      ∀ i, AffineEtaleReduction.comultiplication (A := K) (NaiveOrthogonal.globalRing C') (c' i) = c' i ⊗ₜ[K] c' i) :
    ∃ (g g' : SpecPoint ⟶ E) (t : C ⟶ (B0).object) (t' : C' ⟶ (B0).object),
      IsMonHom t ∧ IsClosedImmersion t.left ∧ IsMonHom t' ∧ IsClosedImmersion t'.left ∧
      t ≫ (B0).inclusion = (toUnit C ≫ g)⁻¹ * (j * (toUnit C ≫ g)) ∧
      t' ≫ (B0).inclusion = (toUnit C' ≫ g')⁻¹ * (j' * (toUnit C' ≫ g')) := by
  let := GroupLikeCoordinates.global_commutative C c hc
  let := GroupLikeCoordinates.global_commutative C' c' hc'
  exact L.quotientFieldCommutativeSubgroups_common_borel D m hm K bs0 j j'

end LocalDensityMass.BasedLattice
