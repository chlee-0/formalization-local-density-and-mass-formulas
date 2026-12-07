import LocalDensityMass.Foundations.FlagVarieties.Families.FlagRationalAction

/-! Whole coefficient-stabilizer factors for the same reduced connected
stabilizers. Reducedness is used only on that component. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The tensor-unit Iso retains every coefficient of an endomorphism. -/
theorem tensorUnit_conjugate_matrix (c : Basis (I ⊕ J) k V)
    (f : Module.End k (k ⊗[k] V)) :
    LinearMap.toMatrix c c ((TensorProduct.lid k V).conjAlgEquiv k f) =
      LinearMap.toMatrix (c.baseChange k) (c.baseChange k) f := by
  have hr (z : k ⊗[k] V) (i : I ⊕ J) :
      c.repr ((TensorProduct.lid k V) z) i = (c.baseChange k).repr z i := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,Finsupp.zero_apply]
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | tmul a v => simp [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_comm]
  ext i j
  simp only [LinearMap.toMatrix_apply]
  change c.repr ((TensorProduct.lid k V) (f ((TensorProduct.lid k V).symm (c j)))) i = _
  rw [hr]
  congr 2
  simp [Basis.baseChange_apply]

/-- Exact scalar normalization of an matrix in any selected graph basis. -/
theorem rationalOperator_toLin {N : ℕ} (b : Basis (Fin N) k V)
    (c : Basis (I ⊕ J) k V)
    (M : Matrix (Fin N) (Fin N)
      (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k))) :
    rationalOperator (Matrix.toLin (b.baseChange _) (b.baseChange _) M) =
      (TensorProduct.lid k V).conjAlgEquiv k
        (Matrix.toLin (b.baseChange k) (b.baseChange k)
          (M.map (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom)) := by
  apply (LinearMap.toMatrix c c).injective
  have h1 := rationalOperator_toMatrix c
    (Matrix.toLin (b.baseChange _) (b.baseChange _) M)
  have h2 := operator_matrix_natural b c
    (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom M
  have h3 := tensorUnit_conjugate_matrix c
    (Matrix.toLin (b.baseChange k) (b.baseChange k)
      (M.map (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom))
  rw [h1,h3]
  convert h2.symm using 1 <;> rfl

/-- Field representation action equals the same normalized Gamma-array operator. -/
theorem rationalOperator_fieldOperators
    (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
    {N : ℕ} (b : Basis (Fin N) k V) (r : SchemeLinear.Representation E b)
    (c : Basis (I ⊕ J) k V)
    (p : NaiveOrthogonal.affineTest (A := k) k ⟶ E) :
    rationalOperator (Matrix.toLin (b.baseChange _) (b.baseChange _)
      (RepresentationOrbit.arrays E b r (NaiveOrthogonal.affineTest (A := k) k) p).matrix) =
      SchemeLinear.fieldOperators E b r p :=
  rationalOperator_toLin b c _

end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
/-- Affine global-section normalization recovers the coordinate homomorphism. -/
theorem affine_field_coordinates {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (p : affine (A := k) k ⟶ affine (A := k) R) :
    (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom.comp
      (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) k) p) = coordinates R p := by
  conv_lhs => rw [← affineMap_coordinates R p]
  apply AlgHom.ext
  intro x
  have h : NaiveOrthogonal.globalHomEquiv (Spec (CommRingCat.of k)) (CommRingCat.of R)
      (Spec.map (CommRingCat.ofHom (coordinates R p).toRingHom)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom = CommRingCat.ofHom (coordinates R p).toRingHom := by
    rw [NaiveOrthogonal.globalHomEquiv_eq,← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrArg (fun ψ : CommRingCat.of R ⟶ CommRingCat.of k => ψ x) h

variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {N : ℕ} (b : Basis (Fin N) k V) (r : Representation E b)
  (s : List (Submodule k V))

omit [IsAlgClosed k] in
/-- Field stability gives a lift through the same whole flag ideal, without radicalization. -/
theorem flagClosed_rational_lift_of_field_stability
    (p : affine (A := k) k ⟶ E)
    (h : ∀ W ∈ s, W.map (fieldAction E b r p).toLinearMap = W) :
    ∃ q : affine (A := k) k ⟶ flagClosedObject E b r s,
      q ≫ flagClosedInclusion E b r s = p := by
  have hi : flagIdeal E b r s ≤ RingHom.ker
      (coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom)).toRingHom := by
    rw [flagIdeal,iSup_le_iff]
    intro W
    rw [iSup_le_iff]
    intro hW
    exact (subspaceIdeal_field_map_iff E b r W p).mpr (h W hW)
  apply (flagClosed_lift_iff E b r s (affine (A := k) k) p).mpr
  intro x hx
  rw [← RepresentationProjectiveCharts.globalIso_coordinates]
  apply (NaiveOrthogonal.affineGlobalEquiv (A := k) k).injective
  exact (congrArg (fun a : coordinateRing E →ₐ[k] k => a x)
    (affine_field_coordinates (p ≫ (ComponentAffine.globalIso E).hom))).trans
      ((hi hx).trans (map_zero _).symm)

variable
  {X : Over (NaiveOrthogonal.Base (A := k))} [IsAffine X.left]
  [LocallyOfFiniteType X.hom] [IsReduced X.left]

/-- Rational lifts kill the whole flag ideal on a reduced finite-type affine source. -/
theorem flagIdeal_le_ker_of_rational_lifts (f : X ⟶ E)
    (h : ∀ p : affine (A := k) k ⟶ X,
      ∃ q : affine (A := k) k ⟶ flagClosedObject E b r s,
        q ≫ flagClosedInclusion E b r s = p ≫ f) :
    flagIdeal E b r s ≤ RingHom.ker (NaiveOrthogonal.globalPullback f).toRingHom := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing X) := ComponentAffine.globalFiniteType X
  intro x hx
  apply IsNilpotent.eq_zero
  apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := k)
  intro ε
  let p := affineMap ε ≫ (ComponentAffine.globalIso X).inv
  obtain ⟨q,hq⟩ := h p
  have hk := (flagClosed_lift_iff E b r s (affine (A := k) k) (p ≫ f)).mp ⟨q,hq⟩ hx
  have he : coordinates (coordinateRing E) ((p ≫ f) ≫ (ComponentAffine.globalIso E).hom) =
      ε.comp (NaiveOrthogonal.globalPullback f) := by
    simp only [p,Category.assoc]
    rw [← AffineFieldFlat.coordinate_expression,← affineMap_comp,coordinates_affineMap]
  rw [← RepresentationProjectiveCharts.globalIso_coordinates] at hk
  have hz := congrArg (NaiveOrthogonal.affineGlobalEquiv (A := k) k) hk
  have hz' : ((NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom.comp
      (NaiveOrthogonal.affineOverHomEquiv (coordinateRing E) (affine (A := k) k)
        ((p ≫ f) ≫ (ComponentAffine.globalIso E).hom))) x = 0 := by
    exact hz.trans (map_zero _)
  rw [affine_field_coordinates,he] at hz'
  exact hz'

/-- The same whole coefficient subscheme receives a source morphism. -/
theorem flagClosed_factor_of_rational_lifts (f : X ⟶ E)
    (h : ∀ p : affine (A := k) k ⟶ X,
      ∃ q : affine (A := k) k ⟶ flagClosedObject E b r s,
        q ≫ flagClosedInclusion E b r s = p ≫ f) :
    ∃ q : X ⟶ flagClosedObject E b r s, q ≫ flagClosedInclusion E b r s = f :=
  (flagClosed_lift_iff E b r s X f).mpr (flagIdeal_le_ker_of_rational_lifts E b r s f h)

end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]
open SubspaceGraphChart
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
  quotientFieldFlagStabilizerConnectedGroup
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (finrank K (s.get t))) ⊕ (Fin (finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))

/-- All affine field points of same T_q preserve each derived stage under the old field action. -/
theorem quotientFieldFlagStabilizerConnected_field_stable
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (p : kTest ⟶ L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q)
    (t : Fin s.length) :
    (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map
      (SchemeLinear.fieldAction _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (p ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ≫
          L.quotientFieldAmbientConnectedInclusion D m hm K)).toLinearMap =
      L.quotientFieldFlagRationalSubspace D m hm K s bs q t := by
  let e := ConnectedOpenGroupImage.baseIso (k := K)
  let a : SpecPoint ⟶ L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q := e.inv ≫ p
  have hp : toUnit kTest ≫ a = p := by
    have he : toUnit kTest = e.hom := Subsingleton.elim _ _
    rw [he]
    exact e.hom_inv_id_assoc p
  have h := L.quotientFieldFlagStabilizerConnected_rational_preserves D m hm K s bs q a false t
  have hg : toUnit kTest ≫ (a ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q) ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K =
      p ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ≫
        L.quotientFieldAmbientConnectedInclusion D m hm K := by
    rw [← Category.assoc,← Category.assoc,hp,Category.assoc]
  rw [hg] at h
  have he := rationalOperator_fieldOperators _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) (bs t)
    (p ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K)
  change (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map
    (SchemeLinear.fieldOperators _ _ _ _) = _
  exact (congrArg (fun f => (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map f) he).symm.trans h

/-- Reducedness of same T_q promotes rational preservation to a whole coefficient factor. -/
theorem quotientFieldFlagStabilizerConnected_coefficient_factor_exists
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃! a : L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q ⟶
      L.quotientFieldFlagClosedObject D m hm K
        (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q),
      a ≫ L.quotientFieldFlagClosedInclusion D m hm K
        (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q) =
      L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ≫
        L.quotientFieldAmbientConnectedInclusion D m hm K := by
  have ht := L.quotientFieldFlagStabilizerConnected_geometry D m hm K s bs q
  letI := ht.1
  letI := ht.2.1
  letI := ht.2.2.1
  obtain ⟨a,ha⟩ := SchemeLinear.flagClosed_factor_of_rational_lifts _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q)
    (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K) (by
      intro p
      apply SchemeLinear.flagClosed_rational_lift_of_field_stability
      intro W hW
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hW
      exact L.quotientFieldFlagStabilizerConnected_field_stable D m hm K s bs q p t)
  refine ⟨a,ha,?_⟩
  intro b hb
  letI : Mono (L.quotientFieldFlagClosedInclusion D m hm K
      (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q)) :=
    SchemeLinear.flagClosedInclusion_mono _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q)
  exact (cancel_mono (L.quotientFieldFlagClosedInclusion D m hm K
    (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q))).mp (hb.trans ha.symm)

/-- Whole morphism into the coefficient group of the same extracted flag. -/
def quotientFieldFlagStabilizerConnectedToCoefficients
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q ⟶
      L.quotientFieldFlagClosedObject D m hm K
        (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q) :=
  (L.quotientFieldFlagStabilizerConnected_coefficient_factor_exists D m hm K s bs q).choose

/-- The whole inclusion triangle into the same ambient group. -/
theorem quotientFieldFlagStabilizerConnectedToCoefficients_triangle
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagStabilizerConnectedToCoefficients D m hm K s bs q ≫
      L.quotientFieldFlagClosedInclusion D m hm K
        (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q) =
      L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ≫
        L.quotientFieldAmbientConnectedInclusion D m hm K :=
  (L.quotientFieldFlagStabilizerConnected_coefficient_factor_exists D m hm K s bs q).choose_spec.1

/-- Both group-map laws and Mono hold for the factor. -/
theorem quotientFieldFlagStabilizerConnectedToCoefficients_group_mono
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    letI := SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q)
    IsMonHom (L.quotientFieldFlagStabilizerConnectedToCoefficients D m hm K s bs q) ∧
      Mono (L.quotientFieldFlagStabilizerConnectedToCoefficients D m hm K s bs q) := by
  let v := L.quotientFieldFlagRationalVectorFlag D m hm K s bs q
  letI := SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) v
  have ht := L.quotientFieldFlagStabilizerConnectedInclusion_geometry D m hm K s bs q
  letI := ht.1
  letI := ht.2
  letI := L.quotientFieldAmbientConnectedInclusion_closed D m hm K
  letI : Mono (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q) :=
    Over.mono_of_mono_left _
  letI : Mono (L.quotientFieldAmbientConnectedInclusion D m hm K) := Over.mono_of_mono_left _
  constructor
  · exact SchemeLinear.flagFactor_isMonHom _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) v _ _
      (L.quotientFieldFlagStabilizerConnectedToCoefficients_triangle D m hm K s bs q)
  · exact mono_of_mono_fac
      (L.quotientFieldFlagStabilizerConnectedToCoefficients_triangle D m hm K s bs q)

/-- Complete ranks give a solvable series for same T_q, with NO series premise. -/
theorem quotientFieldCompleteFlagStabilizerConnected_series
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q) := by
  let v := L.quotientFieldFlagRationalVectorFlag D m hm K s bs q
  letI := SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) v
  have h := L.quotientFieldFlagRationalVectorFlag_complete D m hm K s bs q hs hh hl
  have hmap := L.quotientFieldFlagStabilizerConnectedToCoefficients_group_mono D m hm K s bs q
  letI := hmap.1
  letI := hmap.2
  exact L.quotientFieldCompleteFlag_subgroup_series D m hm K v h.1 h.2.1 h.2.2
    (L.quotientFieldFlagStabilizerConnectedToCoefficients D m hm K s bs q)


/-- The whole factor triangle survives every Scheme test, including nonreduced or empty tests. -/
theorem quotientFieldFlagStabilizerConnectedToCoefficients_on_tests
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (a : X ⟶ L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q) :
    (a ≫ L.quotientFieldFlagStabilizerConnectedToCoefficients D m hm K s bs q) ≫
      L.quotientFieldFlagClosedInclusion D m hm K
        (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q) =
      a ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ≫
        L.quotientFieldAmbientConnectedInclusion D m hm K := by
  rw [Category.assoc,L.quotientFieldFlagStabilizerConnectedToCoefficients_triangle]

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length, Basis
    ((Fin (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) ⊕
      (Fin (finrank K (complement ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Every class at the same chosen Borel rank profile has its component series internally. -/
theorem quotientFieldBorelProfileFlagStabilizerConnected_series
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagStabilizerConnectedObject D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q) :=
  L.quotientFieldCompleteFlagStabilizerConnected_series D m hm K _ bs0 q
    (CompleteFlagBasis.chain_of_character _ _ (L.quotientFieldBorelChevalleyFlag_chain D m hm K))
    rfl (L.quotientFieldBorelChevalleyFlag_last D m hm K)

/-- A candidate in same H, with no supplied series or fixedness premise. -/
def quotientFieldBorelProfileFlagStabilizerCandidate
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :
    BorelSubgroup.Candidate (L.quotientFieldAmbientConnectedObject D m hm K) :=
  L.quotientFieldFlagStabilizerConnectedCandidate D m hm K _ bs0 q
    (L.quotientFieldBorelProfileFlagStabilizerConnected_series D m hm K bs0 q)

/-- The constructed candidate has the same inclusion, not a conjugate or a new subgroup. -/
theorem quotientFieldBorelProfileFlagStabilizerCandidate_inclusion
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :
    (L.quotientFieldBorelProfileFlagStabilizerCandidate D m hm K bs0 q).inclusion =
      L.quotientFieldFlagStabilizerConnectedToWhole D m hm K _ bs0 q ≫
        L.quotientFieldFlagStabilizerInclusion D m hm K _ bs0 q := rfl

/-- Its dimension is still the dimension of the same whole possibly nonreduced stabilizer. -/
theorem quotientFieldBorelProfileFlagStabilizerCandidate_dimension
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldBorelProfileFlagStabilizerCandidate D m hm K bs0 q).object.left =
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 q).left :=
  L.quotientFieldFlagStabilizerConnected_dimension D m hm K _ bs0 q


/-- The same Borel comparison now retains only whole fixedness; its series is constructed internally. -/
theorem quotientFieldBorelProfileFlag_connected_stabilizer_iso_of_fixed
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint))
    (hfix : (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 false q =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q) :
    ∃ e : (L.quotientFieldBorel D m hm K).object ≅
      L.quotientFieldFlagStabilizerConnectedObject D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q,
      e.hom ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q =
        (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ∧
      e.inv ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion =
        L.quotientFieldFlagStabilizerConnectedInclusion D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q ∧
      IsMonHom e.hom ∧ IsMonHom e.inv :=
  L.quotientFieldBorelFlag_connected_stabilizer_iso_of_fixed D m hm K _ bs0 q
    (L.quotientFieldBorelProfileFlagStabilizerConnected_series D m hm K bs0 q) hfix

/-- The same Borel comparison now retains only whole fixedness; its series is constructed internally. -/
theorem quotientFieldBorelProfileFlag_stabilizer_dimension_eq_of_fixed
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint))
    (hfix : (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 false q =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q).left =
      topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left :=
  L.quotientFieldBorelFlag_stabilizer_dimension_eq_of_fixed D m hm K _ bs0 q
    (L.quotientFieldBorelProfileFlagStabilizerConnected_series D m hm K bs0 q) hfix

/-- Nonclosedness at the same chosen Borel gives a larger candidate in same H.
No inclusion of that Borel into this candidate is asserted. -/
theorem quotientFieldBorelFlag_nonclosed_larger_candidate :
    let s0 := L.quotientFieldBorelChevalleyFlag D m hm K
    let q0 := L.quotientFieldFlagBaseClass D m hm K s0 bs0
      (L.quotientFieldBorelFlag_ordered D m hm K)
    ¬ IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s0 bs0 false q0).left) →
    ∃ r : L.quotientFieldFlagClass D m hm K s0 (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left <
        topologicalKrullDim (L.quotientFieldBorelProfileFlagStabilizerCandidate D m hm K bs0 r).object.left := by
  dsimp only
  intro hn
  obtain ⟨r,hr⟩ := L.quotientFieldBorelFlag_nonclosed_larger_connected_stabilizer D m hm K bs0 hn
  exact ⟨r,hr⟩

end LocalDensityMass.BasedLattice
