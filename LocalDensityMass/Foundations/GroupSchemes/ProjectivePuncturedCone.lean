import LocalDensityMass.Foundations.Representations.ProjectiveConeAction
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ProjectiveChartOpenOrbit

/-! The invariant open complement of the zero section in the same cone.
This is an open subscheme of Spec Sym(Vdual), not a projective model. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)

/-- The union of dual-coordinate principal opens in Spec Sym(Vdual). -/
def puncturedConeOpen : (symmetricCone (k := k) (V := V)).left.Opens :=
  ⨆ i, PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i)

/-- Exact complement of the common zero locus of the dual coordinates. -/
theorem puncturedConeOpen_compl :
    (puncturedConeOpen b : Set (symmetricCone (k := k) (V := V)).left) =
      (PrimeSpectrum.zeroLocus (Set.range (dualSymmetricCoordinate b)))ᶜ := by
  classical
  ext x
  have hl : x ∈ puncturedConeOpen b ↔ ∃ i,dualSymmetricCoordinate b i ∉ x.asIdeal :=
    (TopologicalSpace.Opens.mem_iSup
      (x := (x : PrimeSpectrum (SymmetricAlgebra k (Module.Dual k V))))
      (s := fun i => PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i))).trans
        (exists_congr fun i => PrimeSpectrum.mem_basicOpen _ _)
  have hr : x ∈ (PrimeSpectrum.zeroLocus (Set.range (dualSymmetricCoordinate b)))ᶜ ↔
      ¬ ∀ i,dualSymmetricCoordinate b i ∈ x.asIdeal :=
    not_congr ((PrimeSpectrum.mem_zeroLocus
      (R := SymmetricAlgebra k (Module.Dual k V)) x _).trans Set.range_subset_iff)
  exact hl.trans (not_forall.symm.trans hr.symm)

abbrev puncturedCone : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk ((puncturedConeOpen b).ι ≫ (symmetricCone (k := k) (V := V)).hom)

def puncturedConeInclusion : puncturedCone b ⟶ symmetricCone (k := k) (V := V) :=
  Over.homMk (puncturedConeOpen b).ι rfl

theorem puncturedConeInclusion_isOpenImmersion :
    IsOpenImmersion (puncturedConeInclusion b).left := by
  change IsOpenImmersion (puncturedConeOpen b).ι
  infer_instance

instance puncturedConeInclusion_mono : Mono (puncturedConeInclusion b) := by
  constructor
  intro X f g h
  apply Over.OverMorphism.ext
  exact (cancel_mono (puncturedConeOpen b).ι).mp (congrArg (fun a => a.left) h)

def puncturedConeCoordinateOpen (i : Fin n) : (puncturedCone b).left.Opens :=
  (puncturedConeInclusion b).left ⁻¹ᵁ PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i)

/-- The coordinate opens cover this open subscheme. -/
theorem puncturedConeCoordinateOpen_cover : (⨆ i,puncturedConeCoordinateOpen b i) = ⊤ := by
  exact ((puncturedConeOpen b).ι.preimage_iSup _).symm.trans
    (Scheme.Opens.ι_preimage_self _)

/-- Coordinate opens pull back to the global coordinate sections on every scheme. -/
theorem coneCoordinateOpen_preimage {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) (i : Fin n) :
    q.left ⁻¹ᵁ PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i) =
      X.left.basicOpen (coneCoordinates b q i) := by
  let S := CommRingCat.of (SymmetricAlgebra k (Module.Dual k V))
  calc
    _ = q.left ⁻¹ᵁ (Spec S).basicOpen ((Scheme.ΓSpecIso S).inv (dualSymmetricCoordinate b i)) :=
      congrArg (fun U : (Spec S).Opens => q.left ⁻¹ᵁ U)
        (basicOpen_eq_of_affine (R := S) (dualSymmetricCoordinate b i)).symm
    _ = X.left.basicOpen (q.left.appTop ((Scheme.ΓSpecIso S).inv (dualSymmetricCoordinate b i))) :=
      q.left.preimage_basicOpen_top _
    _ = _ := congrArg (fun a : NaiveOrthogonal.globalRing X => X.left.basicOpen a)
      (congrArg (fun f => f (dualSymmetricCoordinate b i))
        (NaiveOrthogonal.globalHomEquiv_eq X.left S q.left)).symm

theorem puncturedConeOpen_preimage {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) :
    q.left ⁻¹ᵁ puncturedConeOpen b = ⨆ i,X.left.basicOpen (coneCoordinates b q i) := by
  exact (q.left.preimage_iSup _).trans (iSup_congr (coneCoordinateOpen_preimage b q))

/-- A matrix row cannot enlarge the union of nonvanishing coordinate opens. -/
theorem vectorBasicOpen_mulVec_le (X : Scheme.{u})
    (M : Matrix (Fin n) (Fin n) Γ(X, ⊤)) (v : Fin n → Γ(X, ⊤)) :
    (⨆ i,X.basicOpen (M.mulVec v i)) ≤ ⨆ i,X.basicOpen (v i) := by
  refine iSup_le fun i => ?_
  change X.basicOpen (∑ j,M i j * v j) ≤ _
  refine Finset.sum_induction (fun j => M i j * v j)
    (fun a : Γ(X, ⊤) => X.basicOpen a ≤ ⨆ j,X.basicOpen (v j)) ?_ ?_ ?_
  · intro a c ha hc
    exact (X.basicOpen_add_le a c).trans (sup_le ha hc)
  · simp
  · intro j _
    rw [X.basicOpen_mul]
    exact inf_le_right.trans (le_iSup (fun j => X.basicOpen (v j)) j)

/-- An inverse matrix gives equality of the whole open, including empty cases. -/
theorem vectorBasicOpen_mulVec_eq (X : Scheme.{u})
    (M N : Matrix (Fin n) (Fin n) Γ(X, ⊤)) (hNM : N*M=1) (v : Fin n → Γ(X, ⊤)) :
    (⨆ i,X.basicOpen (M.mulVec v i)) = ⨆ i,X.basicOpen (v i) := by
  apply le_antisymm (vectorBasicOpen_mulVec_le X M v)
  have h := vectorBasicOpen_mulVec_le X N (M.mulVec v)
  rwa [Matrix.mulVec_mulVec,hNM,Matrix.one_mulVec] at h

/-- A primitive equation gives a cover on ANY scheme, with no affine-test premise. -/
theorem vectorBasicOpen_eq_top_of_primitive (X : Scheme.{u}) (v : Fin n → Γ(X, ⊤))
    (hv : PrimitiveProjective.Primitive v) : (⨆ i,X.basicOpen (v i)) = ⊤ := by
  have h : (⨆ i,PrimeSpectrum.basicOpen (v i)) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (PrimitiveProjective.coordinates_span_eq_top hv)
  have he := X.toSpecΓ.iSup_preimage_eq_top h
  simpa only [Scheme.toSpecΓ_preimage_basicOpen] using he

/-- Canonical factor through this open, from the inverse-image condition. -/
def puncturedConeLift {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V))
    (h : q.left ⁻¹ᵁ puncturedConeOpen b = ⊤) : X ⟶ puncturedCone b :=
  Over.homMk (IsOpenImmersion.lift (puncturedConeOpen b).ι q.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change x ∈ q.left ⁻¹ᵁ puncturedConeOpen b
    rw [h]
    trivial)) (by
      change IsOpenImmersion.lift _ _ _ ≫ ((puncturedConeOpen b).ι ≫ _) = _
      rw [← Category.assoc,IsOpenImmersion.lift_fac]
      exact Over.w q)

@[simp] theorem puncturedConeLift_fac {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V))
    (h : q.left ⁻¹ᵁ puncturedConeOpen b = ⊤) :
    puncturedConeLift b q h ≫ puncturedConeInclusion b = q := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)

/-- Exact invariant-open equation for the same regular cone action on every scheme test. -/
theorem coneAction_preimage_punctured {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    (lift p q ≫ coneAction b E r).left ⁻¹ᵁ puncturedConeOpen b =
      q.left ⁻¹ᵁ puncturedConeOpen b := by
  rw [puncturedConeOpen_preimage,puncturedConeOpen_preimage,coneAction_on_tests,
    conePointAction_coordinates]
  exact vectorBasicOpen_mulVec_eq X.left _ _ (RepresentationOrbit.arrays E b r X p).inverse_mul _

/-- The regular action restricts to the open subscheme. -/
def puncturedConeAction : E ⊗ puncturedCone b ⟶ puncturedCone b :=
  puncturedConeLift b
    (lift (fst E (puncturedCone b)) (snd E (puncturedCone b) ≫ puncturedConeInclusion b) ≫
      coneAction b E r) (by
        rw [coneAction_preimage_punctured]
        change ((snd E (puncturedCone b)).left ≫ (puncturedConeOpen b).ι) ⁻¹ᵁ _ = _
        rw [Scheme.Hom.comp_preimage,Scheme.Opens.ι_preimage_self]
        simp)

/-- Exact full scheme triangle, not only an equality on field points. -/
theorem puncturedConeAction_triangle :
    puncturedConeAction b E r ≫ puncturedConeInclusion b =
      lift (fst E (puncturedCone b)) (snd E (puncturedCone b) ≫ puncturedConeInclusion b) ≫
        coneAction b E r := puncturedConeLift_fac b _ _

/-- Every scheme-test action is the restriction of the same cone action. -/
theorem puncturedConeAction_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ puncturedCone b) :
    (lift p q ≫ puncturedConeAction b E r) ≫ puncturedConeInclusion b =
      lift p (q ≫ puncturedConeInclusion b) ≫ coneAction b E r := by
  rw [Category.assoc,puncturedConeAction_triangle,← Category.assoc,comp_lift,lift_fst]
  simp only [← Category.assoc,lift_snd]

theorem puncturedConeAction_unit :
    lift (1 : puncturedCone b ⟶ E) (𝟙 _) ≫ puncturedConeAction b E r = 𝟙 _ := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  rw [puncturedConeAction_on_tests,Category.id_comp,coneAction_on_tests,conePointAction_one]

theorem puncturedConeAction_associative {X : Over (NaiveOrthogonal.Base (A := k))}
    (p s : X ⟶ E) (q : X ⟶ puncturedCone b) :
    lift (p*s) q ≫ puncturedConeAction b E r =
      lift p (lift s q ≫ puncturedConeAction b E r) ≫ puncturedConeAction b E r := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  simp only [puncturedConeAction_on_tests,coneAction_associative]

theorem puncturedConeAction_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ puncturedCone b) :
    (lift p (lift p⁻¹ q ≫ puncturedConeAction b E r) ≫ puncturedConeAction b E r = q) ∧
      (lift p⁻¹ (lift p q ≫ puncturedConeAction b E r) ≫ puncturedConeAction b E r = q) := by
  constructor <;> apply (cancel_mono (puncturedConeInclusion b)).mp
  · simpa only [puncturedConeAction_on_tests] using (coneAction_inverse b E r p
      (q ≫ puncturedConeInclusion b)).1
  · simpa only [puncturedConeAction_on_tests] using (coneAction_inverse b E r p
      (q ≫ puncturedConeInclusion b)).2

variable (v : Fin n → k) (hv : PrimitiveProjective.Primitive v)

/-- Each old orbit-coordinate open is the exact cone preimage. -/
theorem coneOrbit_preimage_coordinate (i : Fin n) :
    (coneOrbit b E r v).left ⁻¹ᵁ PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i) =
      orbitSourceOpen E b r v i := by
  rw [coneCoordinateOpen_preimage]
  have he := coneOrbit_coordinates b E r v E (𝟙 E)
  rw [Category.id_comp] at he
  rw [he]
  rfl

include hv in
/-- The same primitive orbit lies entirely in the punctured cone. -/
theorem coneOrbit_preimage_punctured :
    (coneOrbit b E r v).left ⁻¹ᵁ puncturedConeOpen b = ⊤ := by
  rw [puncturedConeOpen_preimage]
  have he := coneOrbit_coordinates b E r v E (𝟙 E)
  rw [Category.id_comp] at he
  rw [he]
  exact vectorBasicOpen_eq_top_of_primitive E.left _
    (RepresentationProjectiveOrbit.coefficients_primitive E b r v hv)

def puncturedConeOrbit : E ⟶ puncturedCone b :=
  puncturedConeLift b (coneOrbit b E r v) (coneOrbit_preimage_punctured b E r v hv)

/-- The exact whole cone orbit is recovered through the open inclusion. -/
theorem puncturedConeOrbit_triangle :
    puncturedConeOrbit b E r v hv ≫ puncturedConeInclusion b = coneOrbit b E r v :=
  puncturedConeLift_fac b _ _

/-- Restricted orbit retains every same old coordinate neighborhood. -/
theorem puncturedConeOrbit_preimage_coordinate (i : Fin n) :
    (puncturedConeOrbit b E r v hv).left ⁻¹ᵁ puncturedConeCoordinateOpen b i =
      orbitSourceOpen E b r v i := by
  calc
    _ = (puncturedConeOrbit b E r v hv ≫ puncturedConeInclusion b).left ⁻¹ᵁ
        PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i) :=
      (Scheme.Hom.comp_preimage _ _ _).symm
    _ = (coneOrbit b E r v).left ⁻¹ᵁ PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i) :=
      congrArg (fun f : E ⟶ symmetricCone (k := k) (V := V) => f.left ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i) :
          (symmetricCone (k := k) (V := V)).left.Opens)) (puncturedConeOrbit_triangle b E r v hv)
    _ = _ := coneOrbit_preimage_coordinate b E r v i

end LocalDensityMass.RepresentationProjectiveCharts
