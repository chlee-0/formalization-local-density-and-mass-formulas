import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeCoherence

/-! Regular scalar action from the EXISTING GL1 scheme on the same cone.
No projective object or replacement action class is introduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj Matrix
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

local instance scalarGLGroup : GrpObj (Unitriangular.glObject k 1) :=
  NaiveOrthogonal.groupObject 0

/-- The unique matrix entry identifies GL1 points with units. -/
def scalarArrayEquiv (R : Type u) [CommRing R] [Algebra k R] :
    NaiveOrthogonal.Point (0 : Matrix (Fin 1) (Fin 1) k) R ≃* Rˣ where
  toFun p := ⟨p.matrix 0 0,p.inverse 0 0,by
    simpa [Matrix.mul_apply] using congrArg (fun M => M 0 0) p.mul_inverse,by
    simpa [Matrix.mul_apply] using congrArg (fun M => M 0 0) p.inverse_mul⟩
  invFun a := {
    matrix := Matrix.of fun _ _ => a.val
    inverse := Matrix.of fun _ _ => (a⁻¹).val
    mul_inverse := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    inverse_mul := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    gram_eq := by
      have hz : (0 : Matrix (Fin 1) (Fin 1) k).map (algebraMap k R) = 0 := by
        ext i j
        exact (algebraMap k R).map_zero
      rw [hz,Matrix.mul_zero,Matrix.zero_mul] }
  left_inv p := by
    apply NaiveOrthogonal.Point.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  right_inv a := by apply Units.ext; rfl
  map_mul' p q := by
    apply Units.ext
    change (p.matrix * q.matrix) 0 0 = _
    simp [Matrix.mul_apply]

/-- Every scheme, including nonaffine schemes, sees the represented unit group. -/
def scalarUnitEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ Unitriangular.glObject k 1) ≃* (NaiveOrthogonal.globalRing X)ˣ :=
  (NaiveOrthogonal.schemePointsMulEquiv 0 X).trans (scalarArrayEquiv _)

/-- Pullback of the GL1 point is pullback of its global unit. -/
theorem scalarUnitEquiv_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ Unitriangular.glObject k 1) :
    scalarUnitEquiv X (f ≫ p) =
      Units.map (NaiveOrthogonal.globalPullback f).toRingHom.toMonoidHom
        (scalarUnitEquiv Y p) := by
  apply Units.ext
  change (NaiveOrthogonal.represented 0 (NaiveOrthogonal.overHomEquiv 0 X (f ≫ p))).matrix 0 0 = _
  rw [NaiveOrthogonal.overHomEquiv_comp,NaiveOrthogonal.represented_natural]
  rfl

variable {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V)

/-- Universal scalar rescaling on the same cone, represented by EXISTING GL1. -/
def regularScalarConeAction : Unitriangular.glObject k 1 ⊗ symmetricCone (k := k) (V := V) ⟶
    symmetricCone (k := k) (V := V) :=
  coneRescale b (scalarUnitEquiv _ (fst _ _)).val (snd _ _)

theorem regularScalarConeAction_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift p q ≫ regularScalarConeAction b = coneRescale b (scalarUnitEquiv X p).val q := by
  rw [regularScalarConeAction,coneRescale_precompose]
  have h := congrArg Units.val (scalarUnitEquiv_precompose (lift p q) (fst _ _))
  simp only [lift_fst,Units.coe_map] at h
  change (scalarUnitEquiv X p).val =
    NaiveOrthogonal.globalPullback (lift p q) (scalarUnitEquiv _ (fst _ _)).val at h
  rw [lift_snd,h]

/-- Universal scalar rescaling lifts to the same punctured open. -/
def regularScalarPuncturedAction : Unitriangular.glObject k 1 ⊗ puncturedCone b ⟶
    puncturedCone b :=
  puncturedConeRescale b (scalarUnitEquiv _ (fst _ _)) (snd _ _)

theorem regularScalarPuncturedAction_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ puncturedCone b) :
    lift p q ≫ regularScalarPuncturedAction b =
      puncturedConeRescale b (scalarUnitEquiv X p) q := by
  rw [regularScalarPuncturedAction,puncturedConeRescale_precompose,
    ← scalarUnitEquiv_precompose,lift_fst,lift_snd]

/-- The regular cone morphism has the unit law on every scheme. -/
theorem regularScalarConeAction_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift (1 : X ⟶ Unitriangular.glObject k 1) q ≫ regularScalarConeAction b = q := by
  rw [regularScalarConeAction_on_tests,map_one,Units.val_one,coneRescale_one]

/-- The regular cone morphism has the group multiplication law. -/
theorem regularScalarConeAction_associative {X : Over (NaiveOrthogonal.Base (A := k))}
    (p s : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift (p*s) q ≫ regularScalarConeAction b =
      lift p (lift s q ≫ regularScalarConeAction b) ≫ regularScalarConeAction b := by
  simp only [regularScalarConeAction_on_tests,map_mul,Units.val_mul,coneRescale_mul]

/-- Both inverse-action equations, without a nonzero or affine test premise. -/
theorem regularScalarConeAction_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    (lift p (lift p⁻¹ q ≫ regularScalarConeAction b) ≫ regularScalarConeAction b = q) ∧
    (lift p⁻¹ (lift p q ≫ regularScalarConeAction b) ≫ regularScalarConeAction b = q) := by
  constructor <;> rw [← regularScalarConeAction_associative]
  · rw [mul_inv_cancel,regularScalarConeAction_one]
  · rw [inv_mul_cancel,regularScalarConeAction_one]

theorem regularScalarPuncturedAction_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ puncturedCone b) :
    lift (1 : X ⟶ Unitriangular.glObject k 1) q ≫ regularScalarPuncturedAction b = q := by
  rw [regularScalarPuncturedAction_on_tests,map_one,puncturedConeRescale_one]

theorem regularScalarPuncturedAction_associative {X : Over (NaiveOrthogonal.Base (A := k))}
    (p s : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ puncturedCone b) :
    lift (p*s) q ≫ regularScalarPuncturedAction b =
      lift p (lift s q ≫ regularScalarPuncturedAction b) ≫ regularScalarPuncturedAction b := by
  simp only [regularScalarPuncturedAction_on_tests,map_mul,puncturedConeRescale_mul]

theorem regularScalarPuncturedAction_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ puncturedCone b) :
    (lift p (lift p⁻¹ q ≫ regularScalarPuncturedAction b) ≫ regularScalarPuncturedAction b = q) ∧
    (lift p⁻¹ (lift p q ≫ regularScalarPuncturedAction b) ≫ regularScalarPuncturedAction b = q) := by
  constructor <;> rw [← regularScalarPuncturedAction_associative]
  · rw [mul_inv_cancel,regularScalarPuncturedAction_one]
  · rw [inv_mul_cancel,regularScalarPuncturedAction_one]

/-- The exact canonical scalar unit diagram on the same cone. -/
theorem regularScalarConeAction_unitor :
    (η[Unitriangular.glObject k 1] ▷ symmetricCone (k := k) (V := V)) ≫
      regularScalarConeAction b = (λ_ _).hom :=
  cartesianAction_unit_diagram _ _ _ (regularScalarConeAction_one b (𝟙 _))

theorem regularScalarConeAction_associator :
    (μ[Unitriangular.glObject k 1] ▷ symmetricCone (k := k) (V := V)) ≫
      regularScalarConeAction b =
    (α_ (Unitriangular.glObject k 1) (Unitriangular.glObject k 1) _).hom ≫
      (Unitriangular.glObject k 1 ◁ regularScalarConeAction b) ≫ regularScalarConeAction b :=
  cartesianAction_associator_diagram _ _ _ (fun _ => regularScalarConeAction_associative b)

theorem regularScalarPuncturedAction_unitor :
    (η[Unitriangular.glObject k 1] ▷ puncturedCone b) ≫
      regularScalarPuncturedAction b = (λ_ _).hom :=
  cartesianAction_unit_diagram _ _ _ (regularScalarPuncturedAction_one b (𝟙 _))

theorem regularScalarPuncturedAction_associator :
    (μ[Unitriangular.glObject k 1] ▷ puncturedCone b) ≫ regularScalarPuncturedAction b =
    (α_ (Unitriangular.glObject k 1) (Unitriangular.glObject k 1) _).hom ≫
      (Unitriangular.glObject k 1 ◁ regularScalarPuncturedAction b) ≫ regularScalarPuncturedAction b :=
  cartesianAction_associator_diagram _ _ _ (fun _ => regularScalarPuncturedAction_associative b)

/-- The same open immersion is equivariant for regular scalars. -/
theorem regularScalarInclusion_equivariant :
    regularScalarPuncturedAction b ≫ puncturedConeInclusion b =
      (Unitriangular.glObject k 1 ◁ puncturedConeInclusion b) ≫ regularScalarConeAction b := by
  rw [regularScalarPuncturedAction,puncturedConeRescale_fac]
  have h : (Unitriangular.glObject k 1 ◁ puncturedConeInclusion b) =
      lift (fst _ _) (snd _ _ ≫ puncturedConeInclusion b) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h,regularScalarConeAction_on_tests]

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)

/-- Regular scalar action commutes with the same represented action on every scheme. -/
theorem regularScalarConeAction_commutes {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (s : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift p (lift s q ≫ regularScalarConeAction b) ≫ coneAction b E r =
      lift s (lift p q ≫ coneAction b E r) ≫ regularScalarConeAction b := by
  simp only [regularScalarConeAction_on_tests,coneAction_on_tests]
  exact conePointAction_rescale b E r p q _

theorem regularScalarPuncturedAction_commutes {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (s : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ puncturedCone b) :
    lift p (lift s q ≫ regularScalarPuncturedAction b) ≫ puncturedConeAction b E r =
      lift s (lift p q ≫ puncturedConeAction b E r) ≫ regularScalarPuncturedAction b := by
  rw [regularScalarPuncturedAction_on_tests,regularScalarPuncturedAction_on_tests]
  exact puncturedConeAction_rescale b E r p _ q

/-- In particular, commutation is an equality of morphisms on the universal product. -/
theorem regularScalarPuncturedAction_commuting_diagram :
    lift (fst (E ⊗ Unitriangular.glObject k 1) (puncturedCone b) ≫ fst _ _)
      (lift (fst (E ⊗ Unitriangular.glObject k 1) (puncturedCone b) ≫ snd _ _)
        (snd _ _) ≫ regularScalarPuncturedAction b) ≫ puncturedConeAction b E r =
    lift (fst (E ⊗ Unitriangular.glObject k 1) (puncturedCone b) ≫ snd _ _)
      (lift (fst (E ⊗ Unitriangular.glObject k 1) (puncturedCone b) ≫ fst _ _)
        (snd _ _) ≫ puncturedConeAction b E r) ≫ regularScalarPuncturedAction b :=
  regularScalarPuncturedAction_commutes b E r _ _ _

end LocalDensityMass.RepresentationProjectiveCharts
