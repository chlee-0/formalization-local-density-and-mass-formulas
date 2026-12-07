import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTransitionTestChange

/-! Unit and composition normalization for the OLD test-change coefficient Isos. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct ChangeOfRings
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k V R S T : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T]

/-- The OLD finite-function comparison at identity is the scalar-extension unit. -/
theorem extendPiIso_id (I : Type) [Fintype I] [DecidableEq I] :
    extendPiIso (AlgHom.id k R) I = (ModuleCat.extendScalarsId R).app (ModuleCat.of R (I → R)) := by
  apply Iso.ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (extendPiIso (AlgHom.id k R) I).hom ((1 : R) ⊗ₜ[R,(AlgHom.id k R).toRingHom] x) = _
  rw [extendPiIso_one]
  erw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  rfl

/-- The OLD tensor carrier comparison at identity is the same scalar-extension unit. -/
theorem extendCarrierIso_id :
    extendCarrierIso (V := V) (AlgHom.id k R) =
      (ModuleCat.extendScalarsId R).app (ModuleCat.of R (R ⊗[k] V)) := by
  apply Iso.ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (extendCarrierIso (V := V) (AlgHom.id k R)).hom ((1 : R) ⊗ₜ[R,(AlgHom.id k R).toRingHom] x) = _
  rw [extendCarrierIso_one]
  erw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => rfl

/-- Equality-existence retains EXACTLY the scalar-extension composition Iso. -/
theorem coefficientCompIso_exists (a : R →ₐ[k] S) (b : S →ₐ[k] T) (M : ModuleCat R) :
    ∃ e : (ModuleCat.extendScalars (b.comp a).toRingHom).obj M ≅
      (ModuleCat.extendScalars b.toRingHom).obj ((ModuleCat.extendScalars a.toRingHom).obj M),
      e = (ModuleCat.extendScalarsComp a.toRingHom b.toRingHom).app M :=
  ⟨(ModuleCat.extendScalarsComp a.toRingHom b.toRingHom).app M, rfl⟩

/-- Equality-selected form of same composition, avoiding eager adjunction unfolding. -/
def coefficientCompIso (a : R →ₐ[k] S) (b : S →ₐ[k] T) (M : ModuleCat R) :
    (ModuleCat.extendScalars (b.comp a).toRingHom).obj M ≅
      (ModuleCat.extendScalars b.toRingHom).obj ((ModuleCat.extendScalars a.toRingHom).obj M) :=
  Classical.choose (coefficientCompIso_exists a b M)

/-- This selected Iso equals the construction, including both maps. -/
theorem coefficientCompIso_eq (a : R →ₐ[k] S) (b : S →ₐ[k] T) (M : ModuleCat R) :
    coefficientCompIso a b M = (ModuleCat.extendScalarsComp a.toRingHom b.toRingHom).app M :=
  Classical.choose_spec (coefficientCompIso_exists a b M)

/-- Exact composition value on every old coefficient, with its unit tensors. -/
theorem coefficientCompIso_one (a : R →ₐ[k] S) (b : S →ₐ[k] T) (M : ModuleCat R) (x : M) :
    (coefficientCompIso a b M).hom ((1 : T) ⊗ₜ[R,(b.comp a).toRingHom] x) =
      (1 : T) ⊗ₜ[S,b.toRingHom]
        (show (ModuleCat.extendScalars a.toRingHom).obj M from (1 : S) ⊗ₜ[R,a.toRingHom] x) := by
  rw [coefficientCompIso_eq]
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul a.toRingHom b.toRingHom M x

/-- Composition compares the OLD direct and iterated finite-function coefficient maps. -/
theorem extendPiIso_comp (a : R →ₐ[k] S) (b : S →ₐ[k] T)
    (I : Type) [Fintype I] [DecidableEq I] :
    extendPiIso (b.comp a) I =
      coefficientCompIso a b (ModuleCat.of R (I → R)) ≪≫
        (ModuleCat.extendScalars b.toRingHom).mapIso (extendPiIso a I) ≪≫ extendPiIso b I := by
  apply Iso.ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (extendPiIso (b.comp a) I).hom ((1 : T) ⊗ₜ[R,(b.comp a).toRingHom] x) =
    (extendPiIso b I).hom ((ModuleCat.extendScalars b.toRingHom).map (extendPiIso a I).hom
      ((coefficientCompIso a b _).hom ((1 : T) ⊗ₜ[R,(b.comp a).toRingHom] x)))
  rw [coefficientCompIso_one]
  change _ = (extendPiIso b I).hom ((1 : T) ⊗ₜ[S,b.toRingHom] ((extendPiIso a I).hom ((1 : S) ⊗ₜ[R,a.toRingHom] x)))
  rw [extendPiIso_one, extendPiIso_one, extendPiIso_one]
  rfl

/-- Composition also compares both OLD whole tensor-carrier cancellation maps. -/
theorem extendCarrierIso_comp (a : R →ₐ[k] S) (b : S →ₐ[k] T) :
    extendCarrierIso (V := V) (b.comp a) =
      coefficientCompIso a b (ModuleCat.of R (R ⊗[k] V)) ≪≫
        (ModuleCat.extendScalars b.toRingHom).mapIso (extendCarrierIso (V := V) a) ≪≫
          extendCarrierIso (V := V) b := by
  apply Iso.ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (extendCarrierIso (V := V) (b.comp a)).hom ((1 : T) ⊗ₜ[R,(b.comp a).toRingHom] x) =
    (extendCarrierIso (V := V) b).hom ((ModuleCat.extendScalars b.toRingHom).map (extendCarrierIso (V := V) a).hom
      ((coefficientCompIso a b _).hom ((1 : T) ⊗ₜ[R,(b.comp a).toRingHom] x)))
  rw [coefficientCompIso_one]
  change _ = (extendCarrierIso (V := V) b).hom ((1 : T) ⊗ₜ[S,b.toRingHom]
    ((extendCarrierIso (V := V) a).hom ((1 : S) ⊗ₜ[R,a.toRingHom] x)))
  rw [extendCarrierIso_one, extendCarrierIso_one, extendCarrierIso_one]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => rfl

/-- Equality of coefficient homs transports the OLD source/quotient comparison. -/
theorem extendPiIso_congr (a a' : R →ₐ[k] S) (h : a = a')
    (I : Type) [Fintype I] [DecidableEq I] :
    extendPiIso a I = eqToIso (congrArg (fun v : R →ₐ[k] S =>
      (ModuleCat.extendScalars v.toRingHom).obj (ModuleCat.of R (I → R))) h) ≪≫ extendPiIso a' I := by
  subst a'
  rfl

/-- Equality transports the same whole tensor-carrier comparison. -/
theorem extendCarrierIso_congr (a a' : R →ₐ[k] S) (h : a = a') :
    extendCarrierIso (V := V) a = eqToIso (congrArg (fun v : R →ₐ[k] S =>
      (ModuleCat.extendScalars v.toRingHom).obj (ModuleCat.of R (R ⊗[k] V))) h) ≪≫
        extendCarrierIso (V := V) a' := by
  subst a'
  rfl

section CanonicalCoefficients
variable (X Y Z : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X) (g : Z ⟶ Y)

/-- The OLD global-section algebra hom preserves identity. -/
theorem coefficientGlobalPullback_id :
    NaiveOrthogonal.globalPullback (𝟙 X) = AlgHom.id k (NaiveOrthogonal.globalRing X) := by
  ext x
  simp [NaiveOrthogonal.globalPullback]

/-- The OLD global-section algebra hom sends Scheme composition to scalar composition. -/
theorem coefficientGlobalPullback_comp :
    NaiveOrthogonal.globalPullback (g ≫ f) =
      (NaiveOrthogonal.globalPullback g).comp (NaiveOrthogonal.globalPullback f) := by
  ext x
  simp only [NaiveOrthogonal.globalPullback, AlgHom.comp_toRingHom, AlgHom.coe_mk, RingHom.coe_mk]
  rfl

/-- Unit normalized from the old identity test morphism. -/
def canonicalCoefficientIdIso (M : ModuleCat (NaiveOrthogonal.globalRing X)) :
    (ModuleCat.extendScalars (NaiveOrthogonal.globalPullback (𝟙 X)).toRingHom).obj M ≅ M :=
  eqToIso (congrArg (fun a : NaiveOrthogonal.globalRing X →ₐ[k] NaiveOrthogonal.globalRing X =>
    (ModuleCat.extendScalars a.toRingHom).obj M) (coefficientGlobalPullback_id X)) ≪≫
      (ModuleCat.extendScalarsId (NaiveOrthogonal.globalRing X)).app M

/-- Composition normalized from the old composite Scheme test morphism. -/
def canonicalCoefficientCompIso (M : ModuleCat (NaiveOrthogonal.globalRing X)) :
    (ModuleCat.extendScalars (NaiveOrthogonal.globalPullback (g ≫ f)).toRingHom).obj M ≅
      (ModuleCat.extendScalars (NaiveOrthogonal.globalPullback g).toRingHom).obj
        ((ModuleCat.extendScalars (NaiveOrthogonal.globalPullback f).toRingHom).obj M) :=
  eqToIso (congrArg (fun a : NaiveOrthogonal.globalRing X →ₐ[k] NaiveOrthogonal.globalRing Z =>
    (ModuleCat.extendScalars a.toRingHom).obj M) (coefficientGlobalPullback_comp X Y Z f g)) ≪≫
      coefficientCompIso (NaiveOrthogonal.globalPullback f) (NaiveOrthogonal.globalPullback g) M

/-- The OLD source and quotient finite-function maps satisfy the identity normalization. -/
theorem canonicalExtendPiIso_id (I : Type) [Fintype I] [DecidableEq I] :
    extendPiIso (NaiveOrthogonal.globalPullback (𝟙 X)) I =
      canonicalCoefficientIdIso X (ModuleCat.of (NaiveOrthogonal.globalRing X) (I → NaiveOrthogonal.globalRing X)) := by
  simp only [canonicalCoefficientIdIso, coefficientGlobalPullback_id, eqToIso_refl, Iso.refl_trans]
  exact extendPiIso_id I

/-- Same old ambient carrier satisfies the identity normalization. -/
theorem canonicalExtendCarrierIso_id :
    extendCarrierIso (V := V) (NaiveOrthogonal.globalPullback (𝟙 X)) =
      canonicalCoefficientIdIso X (ModuleCat.of (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X ⊗[k] V)) := by
  simp only [canonicalCoefficientIdIso, coefficientGlobalPullback_id, eqToIso_refl, Iso.refl_trans]
  exact extendCarrierIso_id

/-- The old finite-function comparison on g≫f is its iterated comparison. -/
theorem canonicalExtendPiIso_comp (I : Type) [Fintype I] [DecidableEq I] :
    extendPiIso (NaiveOrthogonal.globalPullback (g ≫ f)) I =
      canonicalCoefficientCompIso X Y Z f g
        (ModuleCat.of (NaiveOrthogonal.globalRing X) (I → NaiveOrthogonal.globalRing X)) ≪≫
        (ModuleCat.extendScalars (NaiveOrthogonal.globalPullback g).toRingHom).mapIso
          (extendPiIso (NaiveOrthogonal.globalPullback f) I) ≪≫
            extendPiIso (NaiveOrthogonal.globalPullback g) I := by
  calc
    _ = eqToIso (congrArg (fun a : NaiveOrthogonal.globalRing X →ₐ[k] NaiveOrthogonal.globalRing Z =>
        (ModuleCat.extendScalars a.toRingHom).obj
          (ModuleCat.of (NaiveOrthogonal.globalRing X) (I → NaiveOrthogonal.globalRing X)))
            (coefficientGlobalPullback_comp X Y Z f g)) ≪≫
          extendPiIso ((NaiveOrthogonal.globalPullback g).comp (NaiveOrthogonal.globalPullback f)) I :=
      extendPiIso_congr _ _ (coefficientGlobalPullback_comp X Y Z f g) I
    _ = _ := by rw [extendPiIso_comp]; rfl

/-- The same whole tensor carrier comparison on g≫f has its composition law. -/
theorem canonicalExtendCarrierIso_comp :
    extendCarrierIso (V := V) (NaiveOrthogonal.globalPullback (g ≫ f)) =
      canonicalCoefficientCompIso X Y Z f g
        (ModuleCat.of (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X ⊗[k] V)) ≪≫
        (ModuleCat.extendScalars (NaiveOrthogonal.globalPullback g).toRingHom).mapIso
          (extendCarrierIso (V := V) (NaiveOrthogonal.globalPullback f)) ≪≫
            extendCarrierIso (V := V) (NaiveOrthogonal.globalPullback g) := by
  calc
    _ = eqToIso (congrArg (fun a : NaiveOrthogonal.globalRing X →ₐ[k] NaiveOrthogonal.globalRing Z =>
        (ModuleCat.extendScalars a.toRingHom).obj
          (ModuleCat.of (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X ⊗[k] V)))
            (coefficientGlobalPullback_comp X Y Z f g)) ≪≫
          extendCarrierIso (V := V) ((NaiveOrthogonal.globalPullback g).comp (NaiveOrthogonal.globalPullback f)) :=
      extendCarrierIso_congr _ _ (coefficientGlobalPullback_comp X Y Z f g)
    _ = _ := by rw [extendCarrierIso_comp]; rfl
/-- Composite-test coefficient comparison retains the entire old graph embedding. -/
theorem canonicalExtendEmbedding_triangle {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (b : Basis (I ⊕ J) k V) (q : X ⟶ object k I J) :
    (ModuleCat.extendScalars (NaiveOrthogonal.globalPullback (g ≫ f)).toRingHom).map
        (ModuleCat.ofHom (scalarEmbedding b (NaiveOrthogonal.globalRing X) (coordinates q))) ≫
      (extendCarrierIso (V := V) (NaiveOrthogonal.globalPullback (g ≫ f))).hom =
    (extendPiIso (NaiveOrthogonal.globalPullback (g ≫ f)) I).hom ≫
      ModuleCat.ofHom (scalarEmbedding b (NaiveOrthogonal.globalRing Z) (coordinates ((g ≫ f) ≫ q))) := by
  have hc := coordinates_precompose (g ≫ f) q
  rw [hc]
  exact extendEmbedding_triangle _ b (coordinates q)

/-- The same composite-test coefficient comparison retains the entire old quotient. -/
theorem canonicalExtendQuotient_triangle {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (b : Basis (I ⊕ J) k V) (q : X ⟶ object k I J) :
    (ModuleCat.extendScalars (NaiveOrthogonal.globalPullback (g ≫ f)).toRingHom).map
        (ModuleCat.ofHom (scalarQuotient b (NaiveOrthogonal.globalRing X) (coordinates q))) ≫
      (extendPiIso (NaiveOrthogonal.globalPullback (g ≫ f)) J).hom =
    (extendCarrierIso (V := V) (NaiveOrthogonal.globalPullback (g ≫ f))).hom ≫
      ModuleCat.ofHom (scalarQuotient b (NaiveOrthogonal.globalRing Z) (coordinates ((g ≫ f) ≫ q))) := by
  have hc := coordinates_precompose (g ≫ f) q
  rw [hc]
  exact extendQuotient_triangle _ b (coordinates q)
end CanonicalCoefficients

end LocalDensityMass.SubspaceGraphChart
