import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeChartRecovery

/-! Regular line character and right-translation compatibility on the
same cone. Line preservation is explicit generically and derived for
the Borel; arbitrary scheme tests and whole morphisms are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj Matrix BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjective
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V) (E H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [GrpObj H]
  (r : SchemeLinear.Representation E b) (j : H ⟶ E) [IsMonHom j]
  (v : Fin n → k) (hv : Primitive v)
  (hl : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (h : X ⟶ H),
    ∃ c : NaiveOrthogonal.globalRing X,
      (RepresentationOrbit.arrays E b r X (h ≫ j)).matrix.mulVec (PrimitiveLine.extend _ v) =
        c • PrimitiveLine.extend _ v)

/-- Same primitive functional, chosen from the vector. -/
def lineCovector : Fin n → k := Classical.choose hv

theorem lineCovector_pairing : dotProduct (lineCovector v hv) v = 1 := Classical.choose_spec hv

/-- Universal contraction, reusing the existing primitive-line functional. -/
def lineScalar {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    NaiveOrthogonal.globalRing X :=
  PrimitiveLine.functional (lineCovector v hv) _
    ((RepresentationOrbit.arrays E b r X (h ≫ j)).matrix.mulVec (PrimitiveLine.extend _ v))

include hl in
theorem lineScalar_eigen {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    (RepresentationOrbit.arrays E b r X (h ≫ j)).matrix.mulVec (PrimitiveLine.extend _ v) =
      lineScalar b E H r j v hv h • PrimitiveLine.extend _ v := by
  obtain ⟨c,hc⟩ := hl X h
  have he : lineScalar b E H r j v hv h = c := by
    rw [lineScalar,hc,PrimitiveLine.functional_smul,
      PrimitiveLine.functional_vector v _ (lineCovector_pairing v hv),mul_one]
  rw [he]
  exact hc

include hl in
theorem lineScalar_isUnit {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    IsUnit (lineScalar b E H r j v hv h) :=
  scalar_isUnit
    (primitive_mulVec _ _ (RepresentationOrbit.arrays E b r X (h ≫ j)).inverse_mul
      (primitive_map (algebraMap k _) hv)) _ (lineScalar_eigen b E H r j v hv hl h)

/-- Pullback preserves the whole contraction on every scheme, without Gamma tensor shortcuts. -/
theorem lineScalar_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (h : Y ⟶ H) :
    lineScalar b E H r j v hv (f ≫ h) =
      NaiveOrthogonal.globalPullback f (lineScalar b E H r j v hv h) := by
  rw [lineScalar,lineScalar,Category.assoc,RepresentationOrbit.arrays_precompose]
  simp [PrimitiveLine.functional,PrimitiveLine.extend,Matrix.mulVec,dotProduct,
    NaiveOrthogonal.Point.map,map_sum,map_mul,AlgHom.commutes]

include hl in
/-- The scalar is a unit on every scheme, derived from both arrays. -/
def lineUnit {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    (NaiveOrthogonal.globalRing X)ˣ := (lineScalar_isUnit b E H r j v hv hl h).unit

include hl in
theorem lineUnit_val {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    (lineUnit b E H r j v hv hl h).val = lineScalar b E H r j v hv h := IsUnit.unit_spec _

include hl in
theorem lineUnit_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (h : Y ⟶ H) :
    lineUnit b E H r j v hv hl (f ≫ h) =
      Units.map (NaiveOrthogonal.globalPullback f).toRingHom.toMonoidHom
        (lineUnit b E H r j v hv hl h) := by
  apply Units.ext
  simp only [lineUnit_val,Units.coe_map,lineScalar_precompose]
  rfl

include hl in
theorem lineUnit_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    lineUnit b E H r j v hv hl (1 : X ⟶ H) = 1 := by
  apply Units.ext
  apply scalar_unique (v := PrimitiveLine.extend (NaiveOrthogonal.globalRing X) v)
    ⟨PrimitiveLine.extend _ (lineCovector v hv),PrimitiveLine.functional_vector v _ (lineCovector_pairing v hv) _⟩
  rw [lineUnit_val]
  have he := lineScalar_eigen b E H r j v hv hl (1 : X ⟶ H)
  rw [MonObj.one_comp] at he
  have hm := congrArg Units.val (map_one (RepresentationProjectiveOrbit.matrixUnits E b r X))
  change (RepresentationOrbit.arrays E b r X 1).matrix = 1 at hm
  rw [hm,Matrix.one_mulVec] at he
  simpa only [Units.val_one,one_smul,PrimitiveLine.extend,Function.comp_def] using he.symm

include hl in
theorem lineUnit_mul {X : Over (NaiveOrthogonal.Base (A := k))} (h t : X ⟶ H) :
    lineUnit b E H r j v hv hl (h*t) =
      lineUnit b E H r j v hv hl h * lineUnit b E H r j v hv hl t := by
  apply Units.ext
  apply scalar_unique (v := PrimitiveLine.extend (NaiveOrthogonal.globalRing X) v)
    ⟨PrimitiveLine.extend _ (lineCovector v hv),PrimitiveLine.functional_vector v _ (lineCovector_pairing v hv) _⟩
  simp only [Units.val_mul,lineUnit_val]
  have he := lineScalar_eigen b E H r j v hv hl (h*t)
  rw [MonObj.mul_comp] at he
  have hm := congrArg Units.val
    (map_mul (RepresentationProjectiveOrbit.matrixUnits E b r X) (h ≫ j) (t ≫ j))
  change (RepresentationOrbit.arrays E b r X ((h ≫ j)*(t ≫ j))).matrix =
    (RepresentationOrbit.arrays E b r X (h ≫ j)).matrix *
      (RepresentationOrbit.arrays E b r X (t ≫ j)).matrix at hm
  rw [hm,← Matrix.mulVec_mulVec,lineScalar_eigen b E H r j v hv hl t,
    Matrix.mulVec_smul,lineScalar_eigen b E H r j v hv hl h,smul_smul] at he
  simpa only [mul_comm,PrimitiveLine.extend,Function.comp_def] using he.symm

local instance lineScalarGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0

include hl in
/-- Regular character into EXISTING GL1, on the same subgroup. -/
def lineCharacter : H ⟶ Unitriangular.glObject k 1 :=
  (scalarUnitEquiv H).symm (lineUnit b E H r j v hv hl (𝟙 H))

include hl in
theorem lineCharacter_on_tests {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    scalarUnitEquiv X (h ≫ lineCharacter b E H r j v hv hl) =
      lineUnit b E H r j v hv hl h := by
  rw [scalarUnitEquiv_precompose,lineCharacter,MulEquiv.apply_symm_apply,
    ← lineUnit_precompose,Category.comp_id]

include hl in
/-- Group-morphism law, rather than a supplied character certificate. -/
theorem lineCharacter_isMonHom : IsMonHom (lineCharacter b E H r j v hv hl) := by
  constructor
  · apply (scalarUnitEquiv _).injective
    have h := lineCharacter_on_tests b E H r j v hv hl
      (1 : (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) ⟶ H)
    rw [lineUnit_one] at h
    have hu : toUnit (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) = 𝟙 _ :=
      toUnit_unique _ _
    simpa only [Hom.one_def,hu,Category.id_comp] using h.trans (map_one (scalarUnitEquiv _)).symm
  · apply (scalarUnitEquiv _).injective
    have h := lineCharacter_on_tests b E H r j v hv hl
      ((fst H H) * (snd H H))
    rw [lineUnit_mul,← lineCharacter_on_tests b E H r j v hv hl,
      ← lineCharacter_on_tests b E H r j v hv hl,← map_mul] at h
    have ht : (lineCharacter b E H r j v hv hl ⊗ₘ lineCharacter b E H r j v hv hl) =
        lift (fst H H ≫ lineCharacter b E H r j v hv hl)
          (snd H H ≫ lineCharacter b E H r j v hv hl) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp only [tensorHom_fst,tensorHom_snd,lift_fst,lift_snd]
    simpa only [Hom.mul_def,lift_fst_snd,Category.id_comp,ht] using h

include hl in
/-- Whole orbit right translation is scalar rescaling by this character. -/
theorem coneOrbit_right {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (h : X ⟶ H) :
    (p*(h ≫ j)) ≫ coneOrbit b E r v =
      coneRescale b (lineUnit b E H r j v hv hl h).val (p ≫ coneOrbit b E r v) := by
  apply coneHom_ext b
  rw [coneOrbit_coordinates,coneRescale_coordinates,coneOrbit_coordinates,lineUnit_val]
  have hm := congrArg Units.val
    (map_mul (RepresentationProjectiveOrbit.matrixUnits E b r X) p (h ≫ j))
  change (RepresentationOrbit.arrays E b r X (p*(h ≫ j))).matrix =
    (RepresentationOrbit.arrays E b r X p).matrix * (RepresentationOrbit.arrays E b r X (h ≫ j)).matrix at hm
  rw [hm,← Matrix.mulVec_mulVec,lineScalar_eigen b E H r j v hv hl h,Matrix.mulVec_smul]

include hl in
/-- Entire regular universal-product orbit triangle, with the character. -/
theorem coneOrbit_right_diagram :
    RightInvariantAffine.action j ≫ coneOrbit b E r v =
      lift (snd E H ≫ lineCharacter b E H r j v hv hl)
        (fst E H ≫ coneOrbit b E r v) ≫ regularScalarConeAction b := by
  rw [regularScalarConeAction_on_tests,lineCharacter_on_tests]
  exact coneOrbit_right b E H r j v hv hl (fst E H) (snd E H)

include hl in
/-- Receiving units preserve the exact normalized chart, with both whole maps retained. -/
theorem coneOrbit_right_normalize {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (h : X ⟶ H) (i : Fin n)
    (hi : IsUnit (coneCoordinates b (p ≫ coneOrbit b E r v) i)) :
    normalizeCone b ((p*(h ≫ j)) ≫ coneOrbit b E r v) i
      (by rw [coneOrbit_right b E H r j v hv hl,coneRescale_coordinates]
          exact (lineUnit b E H r j v hv hl h).isUnit.mul hi) =
      normalizeCone b (p ≫ coneOrbit b E r v) i hi := by
  have ht : ∀ (q z : X ⟶ symmetricCone (k := k) (V := V))
      (hq : IsUnit (coneCoordinates b q i)) (hz : IsUnit (coneCoordinates b z i)),
      q=z → normalizeCone b q i hq = normalizeCone b z i hz := by
    intro q z hq hz h
    cases h
    rfl
  exact (ht _ _ _ _ (coneOrbit_right b E H r j v hv hl p h)).trans
    (normalizeCone_rescale b _ i hi _)


/-- Same source-open lift, using the exact cone-orbit preimage. -/
def orbitSourceLift {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ E) (i : Fin n) (hi : IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) i)) :
    X ⟶ orbitCoordinateSource b E r v i :=
  Over.homMk (IsOpenImmersion.lift (orbitSourceOpen E b r v i).ι q.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change x ∈ q.left ⁻¹ᵁ orbitSourceOpen E b r v i
    have hp := coneOrbit_preimage_coordinate b E r v i
    change (coneOrbit b E r v).left ⁻¹ᵁ coneCoordinateOpen b i = _ at hp
    rw [← hp,← Scheme.Hom.comp_preimage]
    change x ∈ (q ≫ coneOrbit b E r v).left ⁻¹ᵁ coneCoordinateOpen b i
    rw [coneCoordinateOpen,coneCoordinateOpen_preimage,X.left.basicOpen_of_isUnit hi]
    trivial)) (by
      change IsOpenImmersion.lift _ _ _ ≫ (_ ≫ _) = _
      rw [← Category.assoc,IsOpenImmersion.lift_fac]
      exact Over.w q)

theorem orbitSourceLift_fac {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ E) (i : Fin n) (hi : IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) i)) :
    orbitSourceLift b E r v q i hi ≫ orbitCoordinateInclusion b E r v i = q := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

/-- Unit coordinate after any scheme map into the same source open. -/
theorem orbitSourceCoordinate_unit (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ orbitCoordinateSource b E r v i) :
    IsUnit (coneCoordinates b ((q ≫ orbitCoordinateInclusion b E r v i) ≫ coneOrbit b E r v) i) := by
  have h := (orbitCoordinate_isUnit b E r v i).map
    (NaiveOrthogonal.globalPullback q).toRingHom
  rw [Category.assoc,coneCoordinates_precompose]
  exact h

include hl in
/-- Regular Borel right translation on the same D(a_i), not a replacement source. -/
def orbitSourceRightAction (i : Fin n) : orbitCoordinateSource b E r v i ⊗ H ⟶
    orbitCoordinateSource b E r v i :=
  orbitSourceLift b E r v
    (((fst _ _) ≫ orbitCoordinateInclusion b E r v i) * ((snd _ _) ≫ j)) i (by
      rw [coneOrbit_right b E H r j v hv hl,coneRescale_coordinates]
      exact (lineUnit b E H r j v hv hl (snd _ _)).isUnit.mul
        (orbitSourceCoordinate_unit b E r v i (fst _ _)))

include hl in
theorem orbitSourceRightAction_triangle (i : Fin n) :
    orbitSourceRightAction b E H r j v hv hl i ≫ orbitCoordinateInclusion b E r v i =
      ((fst _ _) ≫ orbitCoordinateInclusion b E r v i) * ((snd _ _) ≫ j) :=
  orbitSourceLift_fac b E r v _ i _

theorem orbitNormalization_on_tests (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ orbitCoordinateSource b E r v i) :
    q ≫ (orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ snd _ _) =
      normalizeCone b ((q ≫ orbitCoordinateInclusion b E r v i) ≫ coneOrbit b E r v) i
        (orbitSourceCoordinate_unit b E r v i q) := by
  rw [coneNormalize_chart,normalizeCone_precompose]
  have ht : ∀ (u z : X ⟶ symmetricCone (k := k) (V := V))
      (hu : IsUnit (coneCoordinates b u i)) (hz : IsUnit (coneCoordinates b z i)),
      u=z → normalizeCone b u i hu = normalizeCone b z i hz := by
    intro u z hu hz h
    cases h
    rfl
  apply ht
  simp only [Category.assoc,orbitCoordinateRestriction_triangle]

include hl in
/-- The whole normalized chart is invariant under right translation. -/
theorem orbitSourceRightAction_chart (i : Fin n) :
    orbitSourceRightAction b E H r j v hv hl i ≫
      (orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ snd _ _) =
    fst (orbitCoordinateSource b E r v i) H ≫
      (orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ snd _ _) := by
  rw [orbitNormalization_on_tests,orbitNormalization_on_tests]
  have ht : ∀ (u z : orbitCoordinateSource b E r v i ⊗ H ⟶ symmetricCone (k := k) (V := V))
      (hu : IsUnit (coneCoordinates b u i)) (hz : IsUnit (coneCoordinates b z i)),
      u=z → normalizeCone b u i hu = normalizeCone b z i hz := by
    intro u z hu hz h
    cases h
    rfl
  exact (ht _ _ _ _ (congrArg (fun q => q ≫ coneOrbit b E r v)
    (orbitSourceRightAction_triangle b E H r j v hv hl i))).trans
      (coneOrbit_right_normalize b E H r j v hv hl
        (fst _ _ ≫ orbitCoordinateInclusion b E r v i) (snd _ _) i
        (orbitSourceCoordinate_unit b E r v i (fst _ _)))

include hl in
/-- Exact previous whole chart morphism, now with a regular invariance equation. -/
theorem orbitSourceRightAction_old_chart [IsAffine E.left] (i : Fin n) :
    (orbitSourceRightAction b E H r j v hv hl i).left ≫ orbitSourceOpenChart E b r v i =
      (fst (orbitCoordinateSource b E r v i) H).left ≫ orbitSourceOpenChart E b r v i := by
  rw [← orbitNormalization_eq_old b E r v i]
  exact congrArg (fun f => f.left) (orbitSourceRightAction_chart b E H r j v hv hl i)

end LocalDensityMass.RepresentationProjectiveCharts
