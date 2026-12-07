import LocalDensityMass.Foundations.Representations.ProjectiveRegularScalarAction

/-! Unit-coordinate normalization of the same cone opens,
with the same old quotient chart. No projective replacement is introduced.
 -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)

local instance coneNormalizationGLGroup : GrpObj (Unitriangular.glObject k 1) :=
  NaiveOrthogonal.groupObject 0

/-- The scheme open, with its scheme type explicitly retained. -/
def coneCoordinateOpen (i : Fin n) : (symmetricCone (k := k) (V := V)).left.Opens :=
  PrimeSpectrum.basicOpen (dualSymmetricCoordinate b i)

/-- The coordinate open in the same cone. -/
abbrev coneCoordinateChart (i : Fin n) : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk ((coneCoordinateOpen b i).ι ≫
    (symmetricCone (k := k) (V := V)).hom)

def coneCoordinateInclusion (i : Fin n) : coneCoordinateChart b i ⟶ symmetricCone (k := k) (V := V) :=
  Over.homMk (coneCoordinateOpen b i).ι rfl

instance coneCoordinateInclusion_mono (i : Fin n) : Mono (coneCoordinateInclusion b i) := by
  constructor
  intro X f g h
  apply Over.OverMorphism.ext
  exact (cancel_mono (coneCoordinateOpen b i).ι).mp
    (congrArg (fun a => a.left) h)

/-- A single coordinate whose basic open is all of X is a global unit. -/
theorem coneCoordinate_isUnit {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) (i : Fin n)
    (h : q.left ⁻¹ᵁ coneCoordinateOpen b i = ⊤) :
    IsUnit (coneCoordinates b q i) := by
  rw [coneCoordinateOpen,coneCoordinateOpen_preimage] at h
  apply X.left.toRingedSpace.isUnit_of_isUnit_germ ⊤
  intro x hx
  apply (X.left.toRingedSpace.mem_top_basicOpen _ x).mp
  change x ∈ X.left.basicOpen (coneCoordinates b q i)
  rw [h]
  trivial

theorem coneCoordinateInclusion_isUnit (i : Fin n) :
    IsUnit (coneCoordinates b (coneCoordinateInclusion b i) i) :=
  coneCoordinate_isUnit b _ i (Scheme.Opens.ι_preimage_self _)

/-- Factor a unit-coordinate morphism through the same open. -/
def coneCoordinateLift {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) (i : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) : X ⟶ coneCoordinateChart b i :=
  Over.homMk (IsOpenImmersion.lift (coneCoordinateOpen b i).ι
    q.left (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      change x ∈ q.left ⁻¹ᵁ coneCoordinateOpen b i
      rw [coneCoordinateOpen,coneCoordinateOpen_preimage,X.left.basicOpen_of_isUnit hi]
      trivial)) (by
        change IsOpenImmersion.lift _ _ _ ≫ (_ ≫ _) = _
        rw [← Category.assoc,IsOpenImmersion.lift_fac]
        exact Over.w q)

@[simp] theorem coneCoordinateLift_fac {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) (i : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) :
    coneCoordinateLift b q i hi ≫ coneCoordinateInclusion b i = q := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

/-- Coordinates of an arbitrary scheme point of the same old quotient chart. -/
def normalizedCoordinates (i : Fin n) {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ affine (A := k) (chartRing (k := k) i)) : Fin n → NaiveOrthogonal.globalRing X :=
  fun j => NaiveOrthogonal.affineOverHomEquiv (chartRing (k := k) i) X q (coordinate i j)

theorem normalizedCoordinates_self (i : Fin n) {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ affine (A := k) (chartRing (k := k) i)) : normalizedCoordinates i q i = 1 := by
  simp only [normalizedCoordinates,coordinate_self,map_one]

theorem normalizedCoordinates_precompose (i : Fin n)
    {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ Y)
    (q : Y ⟶ affine (A := k) (chartRing (k := k) i)) :
    normalizedCoordinates i (f ≫ q) = NaiveOrthogonal.globalPullback f ∘ normalizedCoordinates i q := by
  funext j
  simp [normalizedCoordinates,NaiveOrthogonal.affineOverHomEquiv_comp]

/-- A regular coordinate-one slice of the same cone from the same quotient chart. -/
def normalizedConeSection (i : Fin n) : affine (A := k) (chartRing (k := k) i) ⟶
    symmetricCone (k := k) (V := V) := conePoint b _ (normalizedCoordinates i (𝟙 _))

theorem normalizedConeSection_coordinates (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ affine (A := k) (chartRing (k := k) i)) :
    coneCoordinates b (q ≫ normalizedConeSection b i) = normalizedCoordinates i q := by
  rw [coneCoordinates_precompose,normalizedConeSection,conePoint_coordinates]
  simpa only [Category.comp_id] using (normalizedCoordinates_precompose i q (𝟙 _)).symm

/-- Whole quotient chart evaluation, on arbitrary schemes with a unit coordinate. -/
def normalizeCone {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) (i : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) : X ⟶ affine (A := k) (chartRing (k := k) i) :=
  (NaiveOrthogonal.affineOverHomEquiv (chartRing (k := k) i) X).symm
    (evaluate (coneCoordinates b q) i hi)

@[simp] theorem normalizeCone_coordinates {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) (i : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) :
    normalizedCoordinates i (normalizeCone b q i hi) = ratios (coneCoordinates b q) i hi := by
  funext j
  change (NaiveOrthogonal.affineOverHomEquiv _ X
    ((NaiveOrthogonal.affineOverHomEquiv _ X).symm _)) (coordinate i j) = _
  rw [Equiv.apply_symm_apply,evaluate_coordinate]

/-- Every scheme pullback retains the entire old normalized quotient-chart map. -/
theorem normalizeCone_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (q : Y ⟶ symmetricCone (k := k) (V := V)) (i : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) :
    f ≫ normalizeCone b q i hi = normalizeCone b (f ≫ q) i
      (by rw [coneCoordinates_precompose];exact hi.map (NaiveOrthogonal.globalPullback f).toRingHom) := by
  apply (NaiveOrthogonal.affineOverHomEquiv _ X).injective
  rw [NaiveOrthogonal.affineOverHomEquiv_comp,normalizeCone,Equiv.apply_symm_apply,
    normalizeCone,Equiv.apply_symm_apply]
  simpa only [coneCoordinates_precompose] using
    (evaluate_natural (NaiveOrthogonal.globalPullback f) (coneCoordinates b q) i hi)

/-- Extensionality for arbitrary-scheme points of the old chart. -/
theorem normalizedHom_ext (i : Fin n) {X : Over (NaiveOrthogonal.Base (A := k))}
    {q z : X ⟶ affine (A := k) (chartRing (k := k) i)}
    (h : normalizedCoordinates i q = normalizedCoordinates i z) : q = z := by
  apply (NaiveOrthogonal.affineOverHomEquiv _ X).injective
  apply chartHom_ext i
  exact congrFun h

/-- Every point of the coordinate open has a unit coordinate. -/
theorem coneCoordinateTest_isUnit (i : Fin n) {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ coneCoordinateChart b i) :
    IsUnit (coneCoordinates b (q ≫ coneCoordinateInclusion b i) i) := by
  apply coneCoordinate_isUnit b _ i
  change (q.left ≫ (coneCoordinateOpen b i).ι) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage,Scheme.Opens.ι_preimage_self]
  simp

/-- Coordinate and its unique inverse, bundled as a receiving unit. -/
def coneCoordinateUnit (i : Fin n) {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ coneCoordinateChart b i) : (NaiveOrthogonal.globalRing X)ˣ :=
  (coneCoordinateTest_isUnit b i q).unit

@[simp] theorem coneCoordinateUnit_val (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ coneCoordinateChart b i) :
    (coneCoordinateUnit b i q).val = coneCoordinates b (q ≫ coneCoordinateInclusion b i) i :=
  (coneCoordinateTest_isUnit b i q).unit_spec

theorem coneCoordinateUnit_precompose (i : Fin n)
    {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ Y)
    (q : Y ⟶ coneCoordinateChart b i) :
    coneCoordinateUnit b i (f ≫ q) =
      Units.map (NaiveOrthogonal.globalPullback f).toRingHom.toMonoidHom (coneCoordinateUnit b i q) := by
  apply Units.ext
  simp only [coneCoordinateUnit_val,Units.coe_map,Category.assoc,coneCoordinates_precompose,
    Function.comp_apply]
  rfl

/-- Forward regular normalization on the D(X_i). -/
def coneNormalize (i : Fin n) : coneCoordinateChart b i ⟶
    Unitriangular.glObject k 1 ⊗ affine (A := k) (chartRing (k := k) i) :=
  lift ((scalarUnitEquiv _).symm (coneCoordinateUnit b i (𝟙 _)))
    (normalizeCone b (coneCoordinateInclusion b i) i (coneCoordinateInclusion_isUnit b i))

/-- The first projection is precisely the coordinate, as a GL1 point. -/
theorem coneNormalize_unit (i : Fin n) {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ coneCoordinateChart b i) :
    scalarUnitEquiv X (q ≫ coneNormalize b i ≫ fst _ _) = coneCoordinateUnit b i q := by
  rw [coneNormalize,lift_fst,scalarUnitEquiv_precompose,MulEquiv.apply_symm_apply]
  simpa only [Category.comp_id] using (coneCoordinateUnit_precompose b i q (𝟙 _)).symm

/-- The second projection is the entire quotient-chart evaluation. -/
theorem coneNormalize_chart (i : Fin n) {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ coneCoordinateChart b i) :
    q ≫ coneNormalize b i ≫ snd _ _ =
      normalizeCone b (q ≫ coneCoordinateInclusion b i) i (coneCoordinateTest_isUnit b i q) := by
  rw [coneNormalize,lift_snd,normalizeCone_precompose]

/-- Unit rescaling of a coordinate-one chart lies in the same D(X_i). -/
theorem normalizedConeSection_scaled_isUnit (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (s : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ affine (A := k) (chartRing (k := k) i)) :
    IsUnit (coneCoordinates b
      (lift s (q ≫ normalizedConeSection b i) ≫ regularScalarConeAction b) i) := by
  rw [regularScalarConeAction_on_tests,coneRescale_coordinates,normalizedConeSection_coordinates]
  simpa only [Pi.smul_apply,smul_eq_mul,normalizedCoordinates_self,mul_one] using
    (scalarUnitEquiv X s).isUnit

/-- Reverse regular morphism: GL1 rescaling of the same coordinate-one slice. -/
def coneDenormalize (i : Fin n) :
    Unitriangular.glObject k 1 ⊗ affine (A := k) (chartRing (k := k) i) ⟶ coneCoordinateChart b i :=
  coneCoordinateLift b
    (lift (fst _ _) (snd _ _ ≫ normalizedConeSection b i) ≫ regularScalarConeAction b) i
    (normalizedConeSection_scaled_isUnit b i _ _)

/-- Entire reverse triangle on every scheme, not only field points. -/
theorem coneDenormalize_on_tests (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (s : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ affine (A := k) (chartRing (k := k) i)) :
    (lift s q ≫ coneDenormalize b i) ≫ coneCoordinateInclusion b i =
      lift s (q ≫ normalizedConeSection b i) ≫ regularScalarConeAction b := by
  rw [Category.assoc,coneDenormalize,coneCoordinateLift_fac,← Category.assoc,comp_lift,lift_fst]
  simp only [Category.assoc,lift_snd_assoc]

/-- Every reconstructed coordinate is literally the unit times the old chart coordinate. -/
theorem coneDenormalize_coordinates (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (s : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ affine (A := k) (chartRing (k := k) i)) :
    coneCoordinates b ((lift s q ≫ coneDenormalize b i) ≫ coneCoordinateInclusion b i) =
      (scalarUnitEquiv X s).val • normalizedCoordinates i q := by
  rw [coneDenormalize_on_tests,regularScalarConeAction_on_tests,coneRescale_coordinates,
    normalizedConeSection_coordinates]

/-- First inverse equation on the same coordinate open. -/
theorem coneNormalize_denormalize (i : Fin n) :
    coneNormalize b i ≫ coneDenormalize b i = 𝟙 (coneCoordinateChart b i) := by
  apply (cancel_mono (coneCoordinateInclusion b i)).mp
  rw [Category.id_comp]
  have he : coneNormalize b i = lift (coneNormalize b i ≫ fst _ _) (coneNormalize b i ≫ snd _ _) :=
    (lift_comp_fst_snd _).symm
  have hu := coneNormalize_unit b i (𝟙 (coneCoordinateChart b i))
  have hc := coneNormalize_chart b i (𝟙 (coneCoordinateChart b i))
  simp only [Category.id_comp] at hu hc
  apply coneHom_ext b
  rw [he,coneDenormalize_coordinates,hu,coneCoordinateUnit_val,Category.id_comp,hc,
    normalizeCone_coordinates]
  exact (reconstruct _ i (coneCoordinateInclusion_isUnit b i)).symm

/-- Proof-irrelevant transport of unit ratios across a vector equality. -/
private theorem unitRatios_transport {R : Type u} [CommRing R] {m : ℕ}
    (v w : Fin m → R) (i : Fin m) (hv : IsUnit (v i)) (hw : IsUnit (w i))
    (h : v = w) : ratios v i hv = ratios w i hw := by
  cases h
  rfl

/-- Second inverse equation retains both product projections, including nilpotents. -/
theorem coneDenormalize_normalize (i : Fin n) :
    coneDenormalize b i ≫ coneNormalize b i =
      𝟙 (Unitriangular.glObject k 1 ⊗ affine (A := k) (chartRing (k := k) i)) := by
  let P := Unitriangular.glObject k 1 ⊗ affine (A := k) (chartRing (k := k) i)
  have hd := coneDenormalize_coordinates b i (fst _ _) (snd _ _)
  simp only [lift_fst_snd,Category.id_comp] at hd
  apply CartesianMonoidalCategory.hom_ext
  · apply (scalarUnitEquiv _).injective
    rw [Category.assoc,coneNormalize_unit,Category.id_comp]
    apply Units.ext
    rw [coneCoordinateUnit_val,hd]
    simp only [Pi.smul_apply,smul_eq_mul,normalizedCoordinates_self,mul_one]
  · rw [Category.assoc,coneNormalize_chart,Category.id_comp]
    apply normalizedHom_ext i
    rw [normalizeCone_coordinates]
    let a := scalarUnitEquiv P (fst _ _)
    let w := normalizedCoordinates i (snd (Unitriangular.glObject k 1)
      (affine (A := k) (chartRing (k := k) i)))
    have hw_one : w i = 1 := normalizedCoordinates_self i _
    have hw : IsUnit ((a.val • w) i) := by
      change IsUnit (a.val * w i)
      rw [hw_one,mul_one]
      exact a.isUnit
    refine (unitRatios_transport _ _ i _ hw hd).trans ?_
    have hz : (a.val • w) i * (a⁻¹).val = 1 := by
      change (a.val * w i) * (a⁻¹).val = 1
      rw [hw_one,mul_one]
      exact a.mul_inv
    funext j
    change (a.val * w j) * inverse ((a.val • w) i) _ = w j
    rw [inverse_eq_of_mul _ _ _ hz]
    rw [mul_right_comm,a.mul_inv,one_mul]

/-- An k-scheme isomorphism on the same coordinate open. -/
def coneCoordinateNormalizationIso (i : Fin n) :
    coneCoordinateChart b i ≅ Unitriangular.glObject k 1 ⊗ affine (A := k) (chartRing (k := k) i) where
  hom := coneNormalize b i
  inv := coneDenormalize b i
  hom_inv_id := coneNormalize_denormalize b i
  inv_hom_id := coneDenormalize_normalize b i

/-- The entire old chart map is unchanged by a receiving-unit rescaling. -/
theorem normalizeCone_rescale {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) (i : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) (a : (NaiveOrthogonal.globalRing X)ˣ) :
    normalizeCone b (coneRescale b a.val q) i
      (by rw [coneRescale_coordinates];exact a.isUnit.mul hi) = normalizeCone b q i hi := by
  apply normalizedHom_ext i
  rw [normalizeCone_coordinates,normalizeCone_coordinates]
  let v := coneCoordinates b q
  have hv : IsUnit ((a.val • v) i) := a.isUnit.mul hi
  refine (unitRatios_transport _ _ i _ hv (coneRescale_coordinates b _ q)).trans ?_
  have hz : (a.val • v) i * (inverse (v i) hi * (a⁻¹).val) = 1 := by
    change (a.val * v i) * (inverse (v i) hi * (a⁻¹).val) = 1
    calc
      _ = (a.val * (a⁻¹).val) * (v i * inverse (v i) hi) := by ring
      _ = 1 := by rw [a.mul_inv,mul_inverse,one_mul]
  funext j
  change (a.val * v j) * inverse ((a.val • v) i) _ = v j * inverse (v i) hi
  rw [inverse_eq_of_mul _ _ _ hz]
  calc
    _ = (a.val * (a⁻¹).val) * (v j * inverse (v i) hi) := by ring
    _ = _ := by rw [a.mul_inv,one_mul]

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- LITERALLY the same old coordinate open with its structural map. -/
abbrev orbitCoordinateSource (i : Fin n) : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk ((orbitSourceOpen E b r v i).ι ≫ E.hom)

def orbitCoordinateInclusion (i : Fin n) : orbitCoordinateSource b E r v i ⟶ E :=
  Over.homMk (orbitSourceOpen E b r v i).ι rfl

/-- The old source-open restriction has a derived unit coordinate. -/
theorem orbitCoordinate_isUnit (i : Fin n) :
    IsUnit (coneCoordinates b
      (orbitCoordinateInclusion b E r v i ≫ coneOrbit b E r v) i) := by
  apply coneCoordinate_isUnit b _ i
  change ((orbitSourceOpen E b r v i).ι ≫ (coneOrbit b E r v).left) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage,coneCoordinateOpen,coneOrbit_preimage_coordinate,Scheme.Opens.ι_preimage_self]

/-- Restriction of the whole orbit to the same coordinate open. -/
def orbitCoordinateRestriction (i : Fin n) :
    orbitCoordinateSource b E r v i ⟶ coneCoordinateChart b i :=
  coneCoordinateLift b (orbitCoordinateInclusion b E r v i ≫ coneOrbit b E r v)
    i (orbitCoordinate_isUnit b E r v i)

theorem orbitCoordinateRestriction_triangle (i : Fin n) :
    orbitCoordinateRestriction b E r v i ≫ coneCoordinateInclusion b i =
      orbitCoordinateInclusion b E r v i ≫ coneOrbit b E r v :=
  coneCoordinateLift_fac b _ i _

/-- Normalized coordinates are precisely the old coefficient ratios on the same source open. -/
theorem orbitCoordinateNormalization_coordinates (i : Fin n) :
    normalizedCoordinates i
      (orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ snd _ _) =
    ratios (coneCoordinates b (orbitCoordinateInclusion b E r v i ≫ coneOrbit b E r v))
      i (orbitCoordinate_isUnit b E r v i) := by
  rw [coneNormalize_chart,normalizeCone_coordinates]
  exact unitRatios_transport _ _ i _ _
    (congrArg (coneCoordinates b) (orbitCoordinateRestriction_triangle b E r v i))

end LocalDensityMass.RepresentationProjectiveCharts
