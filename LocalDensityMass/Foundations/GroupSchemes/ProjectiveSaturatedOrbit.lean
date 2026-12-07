import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPair
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveOrbitTranslations

/-! Honest scalar-saturated orbits in the same cone and punctured cone.
The compensating scalar in the Borel graph is the INVERSE old character.
No projective object, represented quotient or covering is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)
local instance saturatedGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0

/-- The two old regular actions, evaluated on arbitrary schemes. -/
def saturatedPointAction {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (p : X ⟶ E)
    (q : X ⟶ symmetricCone (k := k) (V := V)) :=
  coneRescale b (scalarUnitEquiv X s).val (conePointAction b E r p q)

theorem saturatedPointAction_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (s : Y ⟶ Unitriangular.glObject k 1) (p : Y ⟶ E)
    (q : Y ⟶ symmetricCone (k := k) (V := V)) :
    f ≫ saturatedPointAction b E r s p q =
      saturatedPointAction b E r (f ≫ s) (f ≫ p) (f ≫ q) := by
  simp only [saturatedPointAction, coneRescale_precompose, conePointAction_precompose,
    scalarUnitEquiv_precompose, Units.coe_map]
  rfl

def saturatedConeAction : (Unitriangular.glObject k 1 ⊗ E) ⊗
    symmetricCone (k := k) (V := V) ⟶ symmetricCone (k := k) (V := V) :=
  saturatedPointAction b E r (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _)

theorem saturatedConeAction_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (p : X ⟶ E)
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift (lift s p) q ≫ saturatedConeAction b E r = saturatedPointAction b E r s p q := by
  rw [saturatedConeAction, saturatedPointAction_precompose]
  simp only [← Category.assoc, lift_fst, lift_snd]

/-- Evaluation for an arbitrary point of the EXISTING product group. -/
theorem saturatedConeAction_evaluate {X : Over (NaiveOrthogonal.Base (A := k))}
    (w : X ⟶ Unitriangular.glObject k 1 ⊗ E)
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift w q ≫ saturatedConeAction b E r =
      saturatedPointAction b E r (w ≫ fst _ _) (w ≫ snd _ _) q := by
  have hw : lift (w ≫ fst _ _) (w ≫ snd _ _) = w := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [hw] using saturatedConeAction_on_tests b E r (w ≫ fst _ _) (w ≫ snd _ _) q

theorem saturatedPointAction_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    saturatedPointAction b E r 1 1 q = q := by
  rw [saturatedPointAction, map_one, Units.val_one, conePointAction_one, coneRescale_one]

theorem saturatedPointAction_mul {X : Over (NaiveOrthogonal.Base (A := k))}
    (s t : X ⟶ Unitriangular.glObject k 1) (p z : X ⟶ E)
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    saturatedPointAction b E r (s*t) (p*z) q =
      saturatedPointAction b E r s p (saturatedPointAction b E r t z q) := by
  simp only [saturatedPointAction, map_mul, Units.val_mul, conePointAction_mul]
  change _ = coneRescale b (scalarUnitEquiv X s).val
    (conePointAction b E r p (conePoint b X
      ((scalarUnitEquiv X t).val • coneCoordinates b (conePointAction b E r z q))))
  rw [conePointAction_rescale]
  exact coneRescale_mul b _ _ _

theorem saturatedPointAction_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (p : X ⟶ E)
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    saturatedPointAction b E r s p (saturatedPointAction b E r s⁻¹ p⁻¹ q) = q ∧
    saturatedPointAction b E r s⁻¹ p⁻¹ (saturatedPointAction b E r s p q) = q := by
  constructor <;> rw [← saturatedPointAction_mul]
  · rw [mul_inv_cancel, mul_inv_cancel, saturatedPointAction_one]
  · rw [inv_mul_cancel, inv_mul_cancel, saturatedPointAction_one]

theorem saturatedConeAction_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift (1 : X ⟶ Unitriangular.glObject k 1 ⊗ E) q ≫ saturatedConeAction b E r = q := by
  rw [saturatedConeAction_evaluate, MonObj.one_comp, MonObj.one_comp, saturatedPointAction_one]

theorem saturatedConeAction_associative {X : Over (NaiveOrthogonal.Base (A := k))}
    (w z : X ⟶ Unitriangular.glObject k 1 ⊗ E)
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift (w*z) q ≫ saturatedConeAction b E r =
      lift w (lift z q ≫ saturatedConeAction b E r) ≫ saturatedConeAction b E r := by
  simp only [saturatedConeAction_evaluate, MonObj.mul_comp]
  exact saturatedPointAction_mul b E r _ _ _ _ _

theorem saturatedConeAction_unitor :
    (η[Unitriangular.glObject k 1 ⊗ E] ▷ symmetricCone (k := k) (V := V)) ≫
      saturatedConeAction b E r = (λ_ _).hom :=
  cartesianAction_unit_diagram _ _ _ (saturatedConeAction_one b E r (𝟙 _))

theorem saturatedConeAction_associator :
    (μ[Unitriangular.glObject k 1 ⊗ E] ▷ symmetricCone (k := k) (V := V)) ≫
      saturatedConeAction b E r =
    (α_ (Unitriangular.glObject k 1 ⊗ E) (Unitriangular.glObject k 1 ⊗ E) _).hom ≫
      ((Unitriangular.glObject k 1 ⊗ E) ◁ saturatedConeAction b E r) ≫ saturatedConeAction b E r :=
  cartesianAction_associator_diagram _ _ _ (fun _ => saturatedConeAction_associative b E r)

variable (v : Fin n → k)

/-- Regular GL1×E orbit, using the OLD entire cone orbit. -/
def saturatedConeOrbit : Unitriangular.glObject k 1 ⊗ E ⟶ symmetricCone (k := k) (V := V) :=
  lift (fst _ _) (snd _ _ ≫ coneOrbit b E r v) ≫ regularScalarConeAction b

theorem saturatedConeOrbit_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (p : X ⟶ E) :
    lift s p ≫ saturatedConeOrbit b E r v = coneRescale b (scalarUnitEquiv X s).val
      (p ≫ coneOrbit b E r v) := by
  rw [saturatedConeOrbit, ← Category.assoc]
  have h : lift s p ≫ lift (fst _ _) (snd _ _ ≫ coneOrbit b E r v) =
      lift s (p ≫ coneOrbit b E r v) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  rw [h, regularScalarConeAction_on_tests]

theorem saturatedConeOrbit_action {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (p : X ⟶ E) :
    lift s p ≫ saturatedConeOrbit b E r v = saturatedPointAction b E r s p
      (conePoint b X (PrimitiveLine.extend _ v)) := by
  rw [saturatedConeOrbit_on_tests, coneOrbit_action]
  rfl

variable (hv : PrimitiveProjective.Primitive v)

/-- The saturated orbit already lands in the same punctured open. -/
def saturatedPuncturedOrbit : Unitriangular.glObject k 1 ⊗ E ⟶ puncturedCone b :=
  lift (fst _ _) (snd _ _ ≫ puncturedConeOrbit b E r v hv) ≫ regularScalarPuncturedAction b

theorem saturatedPuncturedOrbit_triangle :
    saturatedPuncturedOrbit b E r v hv ≫ puncturedConeInclusion b = saturatedConeOrbit b E r v := by
  rw [saturatedPuncturedOrbit, Category.assoc, regularScalarInclusion_equivariant]
  have h : lift (fst (Unitriangular.glObject k 1) E)
      (snd _ _ ≫ puncturedConeOrbit b E r v hv) ≫
        (Unitriangular.glObject k 1 ◁ puncturedConeInclusion b) =
      lift (fst _ _) (snd _ _ ≫ coneOrbit b E r v) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [Category.assoc, puncturedConeOrbit_triangle]
  rw [← Category.assoc, h]
  rfl

variable (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  (j : H ⟶ E) [IsMonHom j] [Mono j]
  (hl : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (h : X ⟶ H),
    ∃ c : NaiveOrthogonal.globalRing X,
      (RepresentationOrbit.arrays E b r X (h ≫ j)).matrix.mulVec (PrimitiveLine.extend _ v) =
        c • PrimitiveLine.extend _ v)

/-- Graph of the INVERSE old Borel character and same subgroup inclusion. -/
def saturatedStabilizerGraph : H ⟶ Unitriangular.glObject k 1 ⊗ E :=
  lift (lineCharacter b E H r j v hv hl)⁻¹ j

theorem saturatedStabilizerGraph_projections :
    saturatedStabilizerGraph b E r v hv H j hl ≫ fst _ _ =
      (lineCharacter b E H r j v hv hl)⁻¹ ∧
    saturatedStabilizerGraph b E r v hv H j hl ≫ snd _ _ = j :=
  ⟨lift_fst _ _, lift_snd _ _⟩

theorem saturatedStabilizerGraph_mono : Mono (saturatedStabilizerGraph b E r v hv H j hl) := by
  constructor
  intro X p q hpq
  apply (cancel_mono j).mp
  have h := congrArg (fun t => t ≫ snd _ _) hpq
  simpa only [Category.assoc, (saturatedStabilizerGraph_projections b E r v hv H j hl).2] using h

theorem saturatedStabilizerGraph_on_tests {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    h ≫ saturatedStabilizerGraph b E r v hv H j hl =
      lift (h ≫ lineCharacter b E H r j v hv hl)⁻¹ (h ≫ j) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [saturatedStabilizerGraph, Category.assoc, GrpObj.comp_inv]

theorem saturatedStabilizerGraph_fixes {X : Over (NaiveOrthogonal.Base (A := k))} (h : X ⟶ H) :
    (h ≫ saturatedStabilizerGraph b E r v hv H j hl) ≫ saturatedConeOrbit b E r v =
      conePoint b X (PrimitiveLine.extend _ v) := by
  rw [saturatedStabilizerGraph_on_tests, saturatedConeOrbit_action, saturatedPointAction,
    conePointAction, conePoint_coordinates, lineScalar_eigen b E H r j v hv hl,
    map_inv, lineCharacter_on_tests, ← lineUnit_val b E H r j v hv hl]
  apply coneHom_ext b
  simp only [coneRescale_coordinates, conePoint_coordinates, ← mul_smul, Units.inv_mul, one_smul]

variable (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E),
    RepresentationProjectiveOrbit.orbitClass E b r v hv X p =
      RepresentationProjectiveOrbit.baseClass v hv X ↔ ∃! h : X ⟶ H, h ≫ j = p)

include hs in
/-- Whole saturated stabilizer, including nonaffine/nonreduced/empty test schemes. -/
theorem saturatedConeOrbit_stabilizer (X : Over (NaiveOrthogonal.Base (A := k)))
    (s : X ⟶ Unitriangular.glObject k 1) (p : X ⟶ E) :
    lift s p ≫ saturatedConeOrbit b E r v = conePoint b X (PrimitiveLine.extend _ v) ↔
      ∃! h : X ⟶ H, h ≫ saturatedStabilizerGraph b E r v hv H j hl = lift s p := by
  constructor
  · intro he
    have hc := congrArg (coneCoordinates b) he
    rw [saturatedConeOrbit_on_tests, coneRescale_coordinates, coneOrbit_coordinates,
      conePoint_coordinates] at hc
    have hp : (RepresentationOrbit.arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v) =
        (scalarUnitEquiv X s)⁻¹.val • PrimitiveLine.extend _ v := by
      have h := congrArg (fun w => (scalarUnitEquiv X s)⁻¹.val • w) hc
      simpa only [← mul_smul, Units.inv_mul, one_smul] using h
    obtain ⟨h,hj,hu⟩ := (hs X p).mp
      ((RepresentationProjectiveOrbit.orbitClass_eq_base_iff E b r v hv X p).mpr ⟨_,hp⟩)
    have hlc := lineScalar_eigen b E H r j v hv hl h
    rw [hj] at hlc
    have hscl : (lineUnit b E H r j v hv hl h) = (scalarUnitEquiv X s)⁻¹ := by
      apply Units.ext
      rw [lineUnit_val]
      exact PrimitiveProjective.scalar_unique (PrimitiveProjective.primitive_map (algebraMap k _) hv)
        _ _ (hlc.symm.trans hp)
    have hscalar : (h ≫ lineCharacter b E H r j v hv hl)⁻¹ = s := by
      apply (scalarUnitEquiv X).injective
      rw [map_inv, lineCharacter_on_tests, hscl, inv_inv]
    refine ⟨h, ?_, ?_⟩
    · change h ≫ saturatedStabilizerGraph b E r v hv H j hl = lift s p
      rw [saturatedStabilizerGraph_on_tests, hscalar, hj]
    · intro z hz
      apply hu z
      have hproj := congrArg (fun q => q ≫ snd _ _) hz
      simpa only [Category.assoc, (saturatedStabilizerGraph_projections b E r v hv H j hl).2,
        lift_snd] using hproj
  · rintro ⟨h,hg,_⟩
    rw [← hg]
    exact saturatedStabilizerGraph_fixes b E r v hv H j hl h

end LocalDensityMass.RepresentationProjectiveCharts
