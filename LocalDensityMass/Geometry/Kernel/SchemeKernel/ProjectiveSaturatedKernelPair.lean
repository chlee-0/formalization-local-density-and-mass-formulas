import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedTranslations
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPair

/-! The same saturated orbit kernel pair, using the old whole graph stabilizer.
The target need not be affine or a group. No quotient certificate is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Module.Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)
local instance pairGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local notation "G" => Unitriangular.glObject k 1 ⊗ E

theorem saturatedConeOrbit_one {X : Over (NaiveOrthogonal.Base (A := k))} :
    (1 : X ⟶ G) ≫ saturatedConeOrbit b E r v =
      conePoint b X (PrimitiveLine.extend _ v) := by
  rw [saturatedConeOrbit_evaluate,saturatedConeAction_one]

/-- Whole multiplication using the existing action laws, with no source geometry premise. -/
theorem saturatedConeOrbit_mul_whole {X : Over (NaiveOrthogonal.Base (A := k))}
    (g h : X ⟶ G) :
    (g*h) ≫ saturatedConeOrbit b E r v =
      lift g (h ≫ saturatedConeOrbit b E r v) ≫ saturatedConeAction b E r := by
  rw [saturatedConeOrbit_evaluate,saturatedConeAction_associative]
  rw [← saturatedConeOrbit_evaluate]

variable (hv : PrimitiveProjective.Primitive v)
  (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  (j : H ⟶ E) [IsMonHom j] [Mono j]
  (hl : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (h : X ⟶ H),
    ∃ c : NaiveOrthogonal.globalRing X,
      (RepresentationOrbit.arrays E b r X (h ≫ j)).matrix.mulVec (PrimitiveLine.extend _ v) =
        c • PrimitiveLine.extend _ v)
local notation "i" => saturatedStabilizerGraph b E r v hv H j hl

/-- The inverse character is multiplicative because the GL1 units commute. -/
theorem saturatedStabilizerGraph_mul {X : Over (NaiveOrthogonal.Base (A := k))}
    (h t : X ⟶ H) : (h*t) ≫ i = (h ≫ i) * (t ≫ i) := by
  letI := lineCharacter_isMonHom b E H r j v hv hl
  apply CartesianMonoidalCategory.hom_ext
  · simp only [MonObj.mul_comp,Category.assoc,
      (saturatedStabilizerGraph_projections b E r v hv H j hl).1,GrpObj.comp_inv]
    apply (scalarUnitEquiv X).injective
    simp only [map_inv,map_mul,mul_inv_rev]
    exact mul_comm _ _
  · simp only [MonObj.mul_comp,Category.assoc,
      (saturatedStabilizerGraph_projections b E r v hv H j hl).2]

theorem saturatedStabilizerGraph_one {X : Over (NaiveOrthogonal.Base (A := k))} :
    (1 : X ⟶ H) ≫ i = 1 := by
  letI := lineCharacter_isMonHom b E H r j v hv hl
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [MonObj.one_comp,Category.assoc,
      (saturatedStabilizerGraph_projections b E r v hv H j hl).1,
      (saturatedStabilizerGraph_projections b E r v hv H j hl).2,GrpObj.comp_inv,inv_one]

/-- Group-morphism compatibility for the same whole graph. -/
theorem saturatedStabilizerGraph_isMonHom : IsMonHom i := by
  constructor
  · have h := saturatedStabilizerGraph_one b E r v hv H j hl
      (X := 𝟙_ (Over (NaiveOrthogonal.Base (A := k))))
    have hu : toUnit (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) = 𝟙 _ := toUnit_unique _ _
    simpa only [Hom.one_def,hu,Category.id_comp] using h
  · have h := saturatedStabilizerGraph_mul b E r v hv H j hl (fst H H) (snd H H)
    have ht : (i ⊗ₘ i) = lift (fst H H ≫ i) (snd H H ≫ i) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [tensorHom_fst,tensorHom_snd,lift_fst,lift_snd]
    simpa only [Hom.mul_def,lift_fst_snd,Category.id_comp,ht] using h

theorem saturatedStabilizerGraph_inv {X : Over (NaiveOrthogonal.Base (A := k))}
    (h : X ⟶ H) : h⁻¹ ≫ i = (h ≫ i)⁻¹ := by
  letI := saturatedStabilizerGraph_isMonHom b E r v hv H j hl
  exact GrpObj.inv_comp h i

/-- Whole right invariance, with the genuine inverse-character graph. -/
theorem saturatedConeOrbit_right {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (h : X ⟶ H) :
    (g * (h ≫ i)) ≫ saturatedConeOrbit b E r v = g ≫ saturatedConeOrbit b E r v := by
  rw [saturatedConeOrbit_mul_whole,saturatedStabilizerGraph_fixes,
    ← saturatedConeOrbit_one b E r v (X := X),← saturatedConeOrbit_mul_whole,mul_one]

variable (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E),
    RepresentationProjectiveOrbit.orbitClass E b r v hv X p =
      RepresentationProjectiveOrbit.baseClass v hv X ↔ ∃! h : X ⟶ H, h ≫ j = p)

include hs in
theorem saturatedConeOrbit_stabilizer_point (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ G) :
    g ≫ saturatedConeOrbit b E r v = conePoint b X (PrimitiveLine.extend _ v) ↔
      ∃! h : X ⟶ H, h ≫ i = g := by
  have hg : lift (g ≫ fst _ _) (g ≫ snd _ _) = g := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [hg] using saturatedConeOrbit_stabilizer b E r v hv H j hl hs X
    (g ≫ fst _ _) (g ≫ snd _ _)

variable {O : Over (NaiveOrthogonal.Base (A := k))}
  (c : O ⟶ symmetricCone (k := k) (V := V)) [Mono c]
  (p : Unitriangular.glObject k 1 ⊗ E ⟶ O) (hp : p ≫ c = saturatedConeOrbit b E r v)

include hs hp in
/-- Every-scheme whole fibres, retaining the g^-1*gprime parameter. -/
theorem saturatedOrbitMap_fibres (X : Over (NaiveOrthogonal.Base (A := k)))
    (g gprime : X ⟶ G) :
    g ≫ p = gprime ≫ p ↔ ∃! h : X ⟶ H, h ≫ i = g⁻¹ * gprime := by
  constructor
  · intro he
    have hc : g ≫ saturatedConeOrbit b E r v = gprime ≫ saturatedConeOrbit b E r v := by
      simpa only [Category.assoc,hp] using congrArg (fun q => q ≫ c) he
    apply (saturatedConeOrbit_stabilizer_point b E r v hv H j hl hs X _).mp
    rw [saturatedConeOrbit_mul_whole,← hc,← saturatedConeOrbit_mul_whole,
      inv_mul_cancel,saturatedConeOrbit_one]
  · rintro ⟨h,hi,_⟩
    apply (cancel_mono c).mp
    simp only [Category.assoc,hp]
    have hgg : g * (h ≫ i) = gprime := by rw [hi,mul_inv_cancel_left]
    rw [← hgg,saturatedConeOrbit_right]

/-- The old group multiplication restricted along the graph. -/
def saturatedOrbitRight : G ⊗ H ⟶ G := fst _ _ * (snd _ _ ≫ i)

theorem saturatedOrbitRight_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (h : X ⟶ H) :
    lift g h ≫ saturatedOrbitRight b E r v hv H j hl = g * (h ≫ i) := by
  simp only [saturatedOrbitRight,MonObj.comp_mul,← Category.assoc,lift_fst,lift_snd]

/-- Right action unit on every test scheme. -/
theorem saturatedOrbitRight_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) : lift g (1 : X ⟶ H) ≫ saturatedOrbitRight b E r v hv H j hl = g := by
  rw [saturatedOrbitRight_on_tests,saturatedStabilizerGraph_one,mul_one]

theorem saturatedOrbitRight_mul {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (h t : X ⟶ H) :
    lift (lift g h ≫ saturatedOrbitRight b E r v hv H j hl) t ≫
      saturatedOrbitRight b E r v hv H j hl =
    lift g (h*t) ≫ saturatedOrbitRight b E r v hv H j hl := by
  rw [saturatedOrbitRight_on_tests,saturatedOrbitRight_on_tests,
    saturatedOrbitRight_on_tests,saturatedStabilizerGraph_mul,mul_assoc]

/-- Both right-translation cancellations retain the subgroup inverse. -/
theorem saturatedOrbitRight_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (h : X ⟶ H) :
    lift (lift g h ≫ saturatedOrbitRight b E r v hv H j hl) h⁻¹ ≫
      saturatedOrbitRight b E r v hv H j hl = g ∧
    lift (lift g h⁻¹ ≫ saturatedOrbitRight b E r v hv H j hl) h ≫
      saturatedOrbitRight b E r v hv H j hl = g := by
  constructor <;> rw [saturatedOrbitRight_mul]
  · rw [mul_inv_cancel,saturatedOrbitRight_one]
  · rw [inv_mul_cancel,saturatedOrbitRight_one]

include hp in
theorem saturatedOrbitRight_invariant :
    saturatedOrbitRight b E r v hv H j hl ≫ p = fst G H ≫ p := by
  apply (cancel_mono c).mp
  simp only [Category.assoc,hp]
  exact saturatedConeOrbit_right b E r v hv H j hl _ _

include hs hp in
/-- Reuse the chart kernel-pair construction with W=G and inclusion=id. -/
def saturatedOrbitKernelPairIso : G ⊗ H ≅ pullback p p := by
  letI := saturatedStabilizerGraph_mono b E r v hv H j hl
  exact OrbitChartKernelPair.iso i (𝟙 G) p (saturatedOrbitRight b E r v hv H j hl)
    (by simp only [Category.comp_id,saturatedOrbitRight])
    (saturatedOrbitRight_invariant b E r v hv H j hl c p hp)
    (fun X g gprime he => by
      simpa only [Category.comp_id] using
        (saturatedOrbitMap_fibres b E r v hv H j hl hs c p hp X g gprime).mp he)

include hs hp in
theorem saturatedOrbitKernelPairIso_inverses :
    (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).hom ≫
      (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).inv = 𝟙 _ ∧
    (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).inv ≫
      (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

include hs hp in
theorem saturatedOrbitKernelPairIso_hom_projections :
    (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).hom ≫ pullback.fst p p = fst G H ∧
    (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).hom ≫ pullback.snd p p =
      saturatedOrbitRight b E r v hv H j hl := by
  exact ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

include hs hp in
theorem saturatedOrbitKernelPairIso_inv_first :
    (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).inv ≫ fst G H = pullback.fst p p :=
  lift_fst _ _

include hs hp in
/-- The whole inverse retains exact graph difference, not a model. -/
theorem saturatedOrbitKernelPairIso_inv_difference :
    (saturatedOrbitKernelPairIso b E r v hv H j hl hs c p hp).inv ≫ (snd G H ≫ i) =
      (pullback.fst p p)⁻¹ * pullback.snd p p := by
  letI := saturatedStabilizerGraph_mono b E r v hv H j hl
  change OrbitChartKernelPair.fromPair i (𝟙 G) p _ ≫ (snd G H ≫ i) = _
  rw [OrbitChartKernelPair.fromPair_difference,OrbitChartKernelPair.difference]
  simp only [Category.comp_id]

end LocalDensityMass.RepresentationProjectiveCharts
