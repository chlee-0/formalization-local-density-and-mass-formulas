import LocalDensityMass.Foundations.GroupSchemes.ProjectivePuncturedCone

/-! Canonical monoidal diagrams and unit rescaling for the same cone actions.
ModObj is not imported: its shared prepared output is absent. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators TensorProduct
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory

/-- The all-test unit equation gives the canonical unitor diagram. -/
theorem cartesianAction_unit_diagram {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (E Y : C) [MonObj E] (a : E ⊗ Y ⟶ Y)
    (h : lift (1 : Y ⟶ E) (𝟙 Y) ≫ a = 𝟙 Y) :
    (η[E] ▷ Y) ≫ a = (λ_ Y).hom := by
  apply (cancel_epi (λ_ Y).inv).mp
  have he : (λ_ Y).inv ≫ (η[E] ▷ Y) = lift (1 : Y ⟶ E) (𝟙 Y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]
  rw [← Category.assoc,he,h,Iso.inv_hom_id]

/-- The all-test associativity equation gives the canonical associator diagram. -/
theorem cartesianAction_associator_diagram {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (E Y : C) [MonObj E] (a : E ⊗ Y ⟶ Y)
    (h : ∀ (X : C) (p s : X ⟶ E) (q : X ⟶ Y),
      lift (p*s) q ≫ a = lift p (lift s q ≫ a) ≫ a) :
    (μ[E] ▷ Y) ≫ a = (α_ E E Y).hom ≫ (E ◁ a) ≫ a := by
  let p : ((E ⊗ E) ⊗ Y) ⟶ E := fst _ _ ≫ fst E E
  let s : ((E ⊗ E) ⊗ Y) ⟶ E := fst _ _ ≫ snd E E
  let q : ((E ⊗ E) ⊗ Y) ⟶ Y := snd _ _
  have he : lift (lift p s) q = 𝟙 _ := by
    dsimp [p,s,q]
    rw [← comp_lift,lift_fst_snd,Category.comp_id,lift_fst_snd]
  have hl : lift (lift p s) q ≫ (μ[E] ▷ Y) = lift (p*s) q := by
    rw [lift_whiskerRight]
    rfl
  have hr : lift (lift p s) q ≫ (α_ E E Y).hom ≫ (E ◁ a) =
      lift p (lift s q ≫ a) := by
    rw [← Category.assoc,lift_lift_associator_hom,lift_whiskerLeft]
  calc
    _ = lift (lift p s) q ≫ (μ[E] ▷ Y) ≫ a := by rw [he,Category.id_comp]
    _ = lift (p*s) q ≫ a := by rw [← Category.assoc,hl]
    _ = lift p (lift s q ≫ a) ≫ a := h _ p s q
    _ = lift (lift p s) q ≫ (α_ E E Y).hom ≫ (E ◁ a) ≫ a := by
      simpa only [Category.assoc] using (congrArg (fun f => f ≫ a) hr).symm
    _ = _ := by rw [he,Category.id_comp]

variable {k : Type u} [Field k] {n : ℕ}
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)

/-- Same regular cone action satisfies the exact ModObj unit field equation. -/
theorem coneAction_unitor :
    (η[E] ▷ symmetricCone (k := k) (V := V)) ≫ coneAction b E r = (λ_ _).hom :=
  cartesianAction_unit_diagram E _ _ (coneAction_unit b E r)

/-- Same regular cone action satisfies the exact ModObj multiplication field equation. -/
theorem coneAction_associator :
    (μ[E] ▷ symmetricCone (k := k) (V := V)) ≫ coneAction b E r =
      (α_ E E _).hom ≫ (E ◁ coneAction b E r) ≫ coneAction b E r :=
  cartesianAction_associator_diagram E _ _ (fun _ => coneAction_associative b E r)

theorem puncturedConeAction_unitor :
    (η[E] ▷ puncturedCone b) ≫ puncturedConeAction b E r = (λ_ _).hom :=
  cartesianAction_unit_diagram E _ _ (puncturedConeAction_unit b E r)

theorem puncturedConeAction_associator :
    (μ[E] ▷ puncturedCone b) ≫ puncturedConeAction b E r =
      (α_ E E _).hom ≫ (E ◁ puncturedConeAction b E r) ≫ puncturedConeAction b E r :=
  cartesianAction_associator_diagram E _ _ (fun _ => puncturedConeAction_associative b E r)

/-- Exact canonical equivariance diagram for the open immersion. -/
theorem puncturedConeInclusion_equivariant :
    puncturedConeAction b E r ≫ puncturedConeInclusion b =
      (E ◁ puncturedConeInclusion b) ≫ coneAction b E r := by
  rw [puncturedConeAction_triangle]
  congr 1

/-- All receiving scalars commute with the whole forward cone action. -/
theorem conePointAction_rescale {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V))
    (a : NaiveOrthogonal.globalRing X) :
    conePointAction b E r p (conePoint b X (a • coneCoordinates b q)) =
      conePoint b X (a • coneCoordinates b (conePointAction b E r p q)) := by
  apply coneHom_ext b
  simp only [conePointAction_coordinates,conePoint_coordinates,Matrix.mulVec_smul]

/-- Scalar rescaling of a morphism into the same cone. -/
def coneRescale {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : NaiveOrthogonal.globalRing X) (q : X ⟶ symmetricCone (k := k) (V := V)) :=
  conePoint b X (a • coneCoordinates b q)

@[simp] theorem coneRescale_coordinates {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : NaiveOrthogonal.globalRing X) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    coneCoordinates b (coneRescale b a q) = a • coneCoordinates b q :=
  conePoint_coordinates b X _

theorem coneRescale_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) : coneRescale b 1 q = q := by
  apply coneHom_ext b
  simp only [coneRescale_coordinates,one_smul]

theorem coneRescale_mul {X : Over (NaiveOrthogonal.Base (A := k))}
    (a c : NaiveOrthogonal.globalRing X) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    coneRescale b (a*c) q = coneRescale b a (coneRescale b c q) := by
  apply coneHom_ext b
  simp only [coneRescale_coordinates,mul_smul]

theorem coneRescale_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (a : NaiveOrthogonal.globalRing Y)
    (q : Y ⟶ symmetricCone (k := k) (V := V)) :
    f ≫ coneRescale b a q = coneRescale b (NaiveOrthogonal.globalPullback f a) (f ≫ q) := by
  apply coneHom_ext b
  rw [coneCoordinates_precompose,coneRescale_coordinates,coneRescale_coordinates,
    coneCoordinates_precompose]
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]

/-- Every receiving unit preserves the exact punctured-cone inverse image. -/
theorem coneRescale_preimage_unit {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : (NaiveOrthogonal.globalRing X)ˣ) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    (coneRescale b (a : NaiveOrthogonal.globalRing X) q).left ⁻¹ᵁ puncturedConeOpen b =
      q.left ⁻¹ᵁ puncturedConeOpen b := by
  rw [puncturedConeOpen_preimage,puncturedConeOpen_preimage,coneRescale_coordinates]
  apply iSup_congr
  intro i
  change X.left.basicOpen ((a : NaiveOrthogonal.globalRing X) * coneCoordinates b q i) = _
  rw [X.left.basicOpen_mul,X.left.basicOpen_of_isUnit a.isUnit,top_inf_eq]

/-- Open-immersion lift of rescaling, without a global primitive premise on q. -/
def puncturedConeRescale {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : (NaiveOrthogonal.globalRing X)ˣ) (q : X ⟶ puncturedCone b) : X ⟶ puncturedCone b :=
  puncturedConeLift b (coneRescale b (a : NaiveOrthogonal.globalRing X)
    (q ≫ puncturedConeInclusion b)) (by
      rw [coneRescale_preimage_unit]
      change (q.left ≫ (puncturedConeOpen b).ι) ⁻¹ᵁ _ = _
      rw [Scheme.Hom.comp_preimage,Scheme.Opens.ι_preimage_self]
      simp)

@[simp] theorem puncturedConeRescale_fac {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : (NaiveOrthogonal.globalRing X)ˣ) (q : X ⟶ puncturedCone b) :
    puncturedConeRescale b a q ≫ puncturedConeInclusion b =
      coneRescale b (a : NaiveOrthogonal.globalRing X) (q ≫ puncturedConeInclusion b) :=
  puncturedConeLift_fac b _ _

/-- Every scheme map retains rescaling by the mapped global unit. -/
theorem puncturedConeRescale_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (a : (NaiveOrthogonal.globalRing Y)ˣ) (q : Y ⟶ puncturedCone b) :
    f ≫ puncturedConeRescale b a q = puncturedConeRescale b
      (Units.map (NaiveOrthogonal.globalPullback f).toRingHom.toMonoidHom a) (f ≫ q) := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  rw [Category.assoc,puncturedConeRescale_fac,coneRescale_precompose,puncturedConeRescale_fac]
  simp only [Units.coe_map,Category.assoc]
  rfl

theorem puncturedConeRescale_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ puncturedCone b) : puncturedConeRescale b 1 q = q := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  rw [puncturedConeRescale_fac,Units.val_one,coneRescale_one]

theorem puncturedConeRescale_mul {X : Over (NaiveOrthogonal.Base (A := k))}
    (a c : (NaiveOrthogonal.globalRing X)ˣ) (q : X ⟶ puncturedCone b) :
    puncturedConeRescale b (a*c) q = puncturedConeRescale b a (puncturedConeRescale b c q) := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  simp only [puncturedConeRescale_fac,Units.val_mul,coneRescale_mul]

theorem puncturedConeRescale_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : (NaiveOrthogonal.globalRing X)ˣ) (q : X ⟶ puncturedCone b) :
    puncturedConeRescale b a (puncturedConeRescale b a⁻¹ q) = q ∧
      puncturedConeRescale b a⁻¹ (puncturedConeRescale b a q) = q := by
  simp only [← puncturedConeRescale_mul,mul_inv_cancel,inv_mul_cancel,
    puncturedConeRescale_one,and_self]

/-- The same regular action commutes with every receiving unit rescaling. -/
theorem puncturedConeAction_rescale {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (a : (NaiveOrthogonal.globalRing X)ˣ) (q : X ⟶ puncturedCone b) :
    lift p (puncturedConeRescale b a q) ≫ puncturedConeAction b E r =
      puncturedConeRescale b a (lift p q ≫ puncturedConeAction b E r) := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  simp only [puncturedConeAction_on_tests,puncturedConeRescale_fac,coneAction_on_tests]
  exact conePointAction_rescale b E r p (q ≫ puncturedConeInclusion b) a.val

/-- Unit rescaling preserves a primitive equation over every ring. -/
theorem primitive_unit_smul {R : Type u} [CommRing R] (a : Rˣ)
    {v : Fin n → R} (hv : PrimitiveProjective.Primitive v) :
    PrimitiveProjective.Primitive ((a : R) • v) := by
  obtain ⟨w,hw⟩ := hv
  refine ⟨(↑a⁻¹ : R) • w,?_⟩
  rw [smul_dotProduct,dotProduct_smul,hw,smul_eq_mul,smul_eq_mul,mul_one,a.inv_mul]

/-- Only the existing globally primitive class formulation is used here. -/
theorem coneRescale_primitiveClass {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : (NaiveOrthogonal.globalRing X)ˣ)
    (q : X ⟶ symmetricCone (k := k) (V := V))
    (hq : PrimitiveProjective.Primitive (coneCoordinates b q)) :
    PrimitiveProjective.point (coneCoordinates b (coneRescale b a.val q))
      (by rw [coneRescale_coordinates];exact primitive_unit_smul a hq) =
        PrimitiveProjective.point (coneCoordinates b q) hq := by
  apply (PrimitiveProjective.point_eq_iff _ _).mpr
  exact ⟨a,coneRescale_coordinates b _ q⟩

/-- Same restricted orbit has its primitive coordinates over every scheme. -/
theorem puncturedConeOrbit_primitive (v : Fin n → k) (hv : PrimitiveProjective.Primitive v)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    PrimitiveProjective.Primitive (coneCoordinates b
      ((p ≫ puncturedConeOrbit b E r v hv) ≫ puncturedConeInclusion b)) := by
  rw [Category.assoc,puncturedConeOrbit_triangle,coneOrbit_coordinates]
  exact PrimitiveProjective.primitive_mulVec _ _ (RepresentationOrbit.arrays E b r X p).inverse_mul
    (PrimitiveProjective.primitive_map (algebraMap k _) hv)

/-- Restricted orbit recovers EXACTLY the same old primitive projective class. -/
theorem puncturedConeOrbit_primitiveClass (v : Fin n → k) (hv : PrimitiveProjective.Primitive v)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    PrimitiveProjective.point (coneCoordinates b
      ((p ≫ puncturedConeOrbit b E r v hv) ≫ puncturedConeInclusion b))
        (puncturedConeOrbit_primitive b E r v hv X p) =
      RepresentationProjectiveOrbit.orbitClass E b r v hv X p := by
  rw [RepresentationProjectiveOrbit.orbitClass_point]
  apply (PrimitiveProjective.point_eq_iff _ _).mpr
  refine ⟨1,?_⟩
  rw [Category.assoc,puncturedConeOrbit_triangle,coneOrbit_coordinates,Units.val_one,one_smul]

/-- Explicit naturality for the genuine inverse-pullback function action. -/
theorem symmetricSchemeAction_natural {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ E) :
    (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f)).comp
        ((symmetricSchemeAction b E r Y p).toAlgHom.restrictScalars k) =
      ((symmetricSchemeAction b E r X (f ≫ p)).toAlgHom.restrictScalars k).comp
        (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f)) := by
  change (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f)).comp
      ((symmetricSchemeEquiv b E r Y p⁻¹).toAlgHom.restrictScalars k) =
    ((symmetricSchemeEquiv b E r X (f ≫ p)⁻¹).toAlgHom.restrictScalars k).comp
      (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f))
  rw [← GrpObj.comp_inv]
  exact symmetricSchemeEquiv_natural b E r f p⁻¹

end LocalDensityMass.RepresentationProjectiveCharts
