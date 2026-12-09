import LocalDensityMass.Foundations.CotangentTheory.AdaptedMinorNeighborhood

/-! Complete bare-polynomial Jacobian rows of the adapted raw presentation.
Old relations are retained and separated from the new relations by genuine
ambient derivations. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.JacobianSeparation
universe u
variable {R : Type u} [CommRing R]
variable {ι ρ σ : Type*} [Fintype ι] [Fintype ρ] [Fintype σ] [DecidableEq σ]

/-- A projection killing old rows and invertible on new rows separates the
complete family. No field or flatness hypothesis is required. -/
theorem independent_fromRows (X : Matrix σ ι R) (O : Matrix ρ ι R)
    (V : Matrix ι σ R) (ho : LinearIndependent R O.row)
    (hz : O * V = 0) (hx : IsUnit (X * V)) :
    LinearIndependent R (Matrix.row (Sum.elim X O : Matrix (σ ⊕ ρ) ι R)) := by
  classical
  let M : Matrix (σ ⊕ ρ) ι R := Matrix.of (Sum.elim X O)
  change LinearIndependent R M.row
  apply Matrix.vecMul_injective_iff.mp
  change Function.Injective (Matrix.vecMulLinear M)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  change w ᵥ* M = 0 at hw
  have hsplit : w ᵥ* M =
      (w ∘ Sum.inl) ᵥ* X + (w ∘ Sum.inr) ᵥ* O := by
    ext j
    simp only [M, Matrix.vecMul, dotProduct, Fintype.sum_sum_type] <;> rfl
  rw [hsplit] at hw
  have hnew : (w ∘ Sum.inl) ᵥ* (X * V) = 0 := by
    have h := congrArg (fun z => z ᵥ* V) hw
    simpa only [Matrix.add_vecMul, Matrix.vecMul_vecMul, hz,
      Matrix.vecMul_zero, add_zero, Matrix.zero_vecMul] using h
  have hn : w ∘ Sum.inl = 0 :=
    Matrix.vecMul_injective_of_isUnit hx (hnew.trans (Matrix.zero_vecMul _).symm)
  have hold : (w ∘ Sum.inr) ᵥ* O = 0 := by simpa only [hn, Matrix.zero_vecMul, zero_add] using hw
  have ho' : w ∘ Sum.inr = 0 :=
    (Matrix.vecMul_injective_iff.mpr ho) (hold.trans (Matrix.zero_vecMul _).symm)
  ext i
  cases i with
  | inl i => exact congrFun hn i
  | inr i => exact congrFun ho' i

end LocalDensityMass.JacobianSeparation
namespace LocalDensityMass.LiteralDividedPresentation
open MvPolynomial
universe u
variable {A E S : Type u} [CommRing A] [CommRing E] [CommRing S]
  [Algebra A E] [Algebra A S]
variable {ι ρ σ : Type*} [Fintype ι] [Fintype ρ] [Fintype σ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (f : E →ₐ[A] S) (δ : σ → Derivation A E E)

/-- Ambient derivatives with matrix multiplication, retaining all signs. -/
def ambientMatrix : Matrix σ σ S := fun i j => f (δ j (g i))

/-- All old bare polynomial rows, after the coefficient map. -/
def oldRows : Matrix ρ (σ ⊕ ι) S :=
  fun r z => match z with
    | Sum.inl _ => 0
    | Sum.inr z => f (aeval P.val (pderiv z (P.relation r)))

/-- All new bare polynomial rows retain both pi entries and signed lift partials. -/
def newRows : Matrix σ (σ ⊕ ι) S := by
  classical
  exact fun i z => match z with
    | Sum.inl z => if z = i then algebraMap A S π else 0
    | Sum.inr z => -f (aeval P.val (pderiv z (P.σ (g i))))

/-- Evaluated coordinate velocities, zero on the new divided variables. -/
def velocities : Matrix (σ ⊕ ι) σ S :=
  fun z i => match z with
    | Sum.inl _ => 0
    | Sum.inr z => f (δ i (P.val z))

omit [Fintype σ] [DecidableEq σ] in
/-- Ambient derivations annihilate every old relation. -/
theorem derivative_relation (r : ρ) (i : σ) :
    ∑ z, aeval P.val (pderiv z (P.relation r)) * δ i (P.val z) = 0 := by
  simpa only [P.aeval_val_relation, map_zero] using
    (derivative_polynomial P.toPresentation (δ i) (P.relation r)).symm

omit [DecidableEq σ] in
/-- The old polynomial Jacobian vanishes against velocities. -/
theorem oldRows_velocities : oldRows P (σ := σ) f * velocities P f δ = 0 := by
  classical
  ext r i
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, oldRows, velocities, zero_mul,
    Finset.sum_const_zero, zero_add, ← map_mul, ← map_sum]
  simp only [derivative_relation P δ, map_zero, Matrix.zero_apply]

/-- The signed new block recovers the ambient derivatives by chain rule. -/
theorem newRows_velocities : newRows P π g f * velocities P f δ =
    -(ambientMatrix g f δ) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, newRows, velocities, mul_zero,
    Finset.sum_const_zero, zero_add, neg_mul, ← map_mul]
  change (∑ z, -f (aeval P.val (pderiv z (P.σ (g i))) * δ j (P.val z))) = -f (δ j (g i))
  rw [Finset.sum_neg_distrib, ← map_sum, ← derivative_lift P.toPresentation (δ j) (g i)]

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- Old submersivity gives independence of ALL old rows after any coefficient
map, including the zero target ring. -/
theorem oldRows_independent : LinearIndependent S (oldRows P (σ := σ) f).row := by
  classical
  let M : Matrix ρ ρ E := fun i j => aeval P.val (pderiv (P.map j) (P.relation i))
  have hm : IsUnit M.det := by
    have hmat : Mᵀ = (aeval P.val).toRingHom.mapMatrix P.jacobiMatrix := by
      ext i j
      change aeval P.val (pderiv (P.map i) (P.relation j)) = _
      exact congrArg (aeval P.val)
        (Algebra.PreSubmersivePresentation.jacobiMatrix_apply P.toPreSubmersivePresentation i j).symm
    rw [← Matrix.det_transpose M, hmat, ← RingHom.map_det]
    have hP := P.jacobian_isUnit
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply] at hP
    exact hP
  have hu : IsUnit (f.toRingHom.mapMatrix M) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [← RingHom.map_det]; exact hm.map f.toRingHom)
  have hli := Matrix.linearIndependent_rows_of_isUnit hu
  let q : ((σ ⊕ ι) → S) →ₗ[S] (ρ → S) :=
    { toFun := fun x i => x (Sum.inr (P.map i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp q
  exact hli

/-- The COMPLETE old-plus-new bare Jacobian is independent whenever the ambient derivative matrix is invertible. No raw-flatness premise is used. -/
theorem fullRows_independent (hm : IsUnit (ambientMatrix g f δ)) :
    LinearIndependent S (Matrix.row (Sum.elim (newRows P π g f) (oldRows P (σ := σ) f))) := by
  apply JacobianSeparation.independent_fromRows _ _ (velocities P f δ)
    (oldRows_independent P f) (oldRows_velocities P f δ)
  rw [newRows_velocities]
  exact hm.neg


variable (q : AffineDilatation.Presentation A E π g →ₐ[A] S)
  (hq : q.comp (AffineDilatation.baseMap A E π g) = f)

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- The raw presentation keeps every old polynomial coordinate. -/
theorem presentation_val_inr (z : ι) :
    (presentation P.toPresentation π g).val (Sum.inr z) =
      AffineDilatation.baseMap A E π g (P.val z) := rfl

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
include hq in
/-- Evaluation of all renamed old polynomials agrees with the coefficient map. -/
theorem evaluate_rename (p : MvPolynomial ι A) :
    q (aeval (presentation P.toPresentation π g).val (rename Sum.inr p)) =
      f (aeval P.val p) := by
  rw [aeval_rename]
  have h : aeval ((presentation P.toPresentation π g).val ∘ Sum.inr) =
      (AffineDilatation.baseMap A E π g).comp (aeval P.val) := by
    ext z
    simp only [aeval_X, AlgHom.comp_apply]
    exact presentation_val_inr P π g z
  rw [h]
  exact AlgHom.congr_fun hq _

/-- The complete bare-polynomial Jacobian evaluated at the raw point. -/
def evaluatedRows : Matrix (σ ⊕ ρ) (σ ⊕ ι) S :=
  fun r z => q (aeval (presentation P.toPresentation π g).val
    (pderiv z ((presentation P.toPresentation π g).relation r)))

omit [Fintype ι] [Fintype σ] in
include hq in
/-- Both blocks are literal partial derivatives of the COMPLETE raw relations. -/
theorem evaluatedRows_eq : evaluatedRows P π g q =
    Sum.elim (newRows P π g f) (oldRows P (σ := σ) f) := by
  classical
  ext r z
  cases r with
  | inl r =>
    cases z with
    | inl z =>
      change q (aeval (presentation P.toPresentation π g).val
        (pderiv (Sum.inl z) ((presentation P.toPresentation π g).relation (Sum.inl r)))) =
        (if z = r then algebraMap A S π else 0)
      simp only [presentation_relation_inl, equation_pderiv_inl]
      split_ifs <;> simp
    | inr z =>
      change q (aeval (presentation P.toPresentation π g).val
        (pderiv (Sum.inr z) ((presentation P.toPresentation π g).relation (Sum.inl r)))) =
        -f (aeval P.val (pderiv z (P.σ (g r))))
      simp only [presentation_relation_inl, equation_pderiv_inr, map_neg]
      rw [evaluate_rename P π g f q hq]
  | inr r =>
    cases z with
    | inl z =>
      change q (aeval (presentation P.toPresentation π g).val
        (pderiv (Sum.inl z) ((presentation P.toPresentation π g).relation (Sum.inr r)))) = 0
      have hz : pderiv (Sum.inl z) (rename Sum.inr (P.relation r)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        intro h
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
        cases hi
      simp [presentation_relation_inr, hz]
    | inr z =>
      change q (aeval (presentation P.toPresentation π g).val
        (pderiv (Sum.inr z) ((presentation P.toPresentation π g).relation (Sum.inr r)))) =
        f (aeval P.val (pderiv z (P.relation r)))
      simp only [presentation_relation_inr, pderiv_rename Sum.inr_injective]
      rw [evaluate_rename P π g f q hq]

include hq in
theorem evaluatedRows_independent
    (hm : IsUnit (ambientMatrix g f δ)) :
    LinearIndependent S (evaluatedRows P π g q).row := by
  rw [evaluatedRows_eq P π g f q hq]
  exact fullRows_independent P π g f δ hm

end LocalDensityMass.LiteralDividedPresentation
namespace LocalDensityMass.JacobianSeparation
universe u
variable {k : Type u} [Field k] {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ]

/-- Every relation row is retained when selecting a genuine bare-polynomial
column minor; the empty family is allowed. -/
theorem finite_rows_minor (M : Matrix ρ ι k) (hM : LinearIndependent k M.row) :
    ∃ c : ρ ↪ ι, Matrix.det (fun i j => M i (c j)) ≠ 0 := by
  classical
  let e := Fintype.equivFin ρ
  let z := Fintype.equivFin ι
  have hi : LinearIndependent k (fun i j => M (e.symm i) (z.symm j)) := by
    let q : (ι → k) →ₗ[k] (Fin (Fintype.card ι) → k) :=
      { toFun := fun x j => x (z.symm j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply (hM.comp e.symm e.symm.injective).map' q
    apply LinearMap.ker_eq_bot.mpr
    intro x y h
    ext i
    simpa [q] using congrFun h (z i)
  obtain ⟨c, hc⟩ := IdentityJacobianMinor.independent_rows_minor _ hi
  refine ⟨⟨fun i => z.symm (c (e i)), z.symm.injective.comp (c.injective.comp e.injective)⟩, ?_⟩
  let D : Matrix ρ ρ k := fun i j => M i (z.symm (c (e j)))
  let H : Matrix (Fin (Fintype.card ρ)) (Fin (Fintype.card ρ)) k :=
    Matrix.of (fun i j => M (e.symm i) (z.symm (c j)))
  have heq : H = Matrix.reindex e e D := by
    ext i j
    change M (e.symm i) (z.symm (c j)) =
      M (e.symm i) (z.symm (c (e (e.symm j))))
    rw [e.apply_symm_apply]
  have hc' : H.det ≠ 0 := hc
  rw [heq, Matrix.det_reindex_self] at hc'
  exact hc'

end LocalDensityMass.JacobianSeparation

namespace LocalDensityMass.LiteralDividedPresentation
open MvPolynomial
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
variable {ι ρ : Type*} [Fintype ρ]

/-- A genuine polynomial column minor retaining every relation of the presentation. -/
def bareMinor [DecidableEq ρ] (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι) : MvPolynomial ι A :=
  Matrix.det (fun i j => pderiv (c j) (Q.relation i))

/-- Both coefficient evaluation and the point preserve the full minor. -/
theorem bareMinor_eval [DecidableEq ρ] {S : Type u} [CommRing S] [Algebra A S]
    (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι) (q : R →ₐ[A] S) :
    q (aeval Q.val (bareMinor Q c)) =
      Matrix.det (fun i j => q (aeval Q.val (pderiv (c j) (Q.relation i)))) := by
  classical
  let M : Matrix ρ ρ (MvPolynomial ι A) := Matrix.of (fun i j => pderiv (c j) (Q.relation i))
  exact RingHom.map_det (q.comp (aeval Q.val)).toRingHom M

variable {E : Type u} [CommRing E] [Algebra A E]
variable [DecidableEq ρ]
variable {σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (ε : E →ₐ[A] A) (hdiv : ∀ i, ∃ z : A, ε (g i) = π * z)
  (δ : σ → Derivation A E E)

/-- Nonzero residue full-row minors lift to unit integral point values.
The raw point is constructed from the counit divisions. -/
theorem raw_identity_minor (k : Type u) [Field k] [Algebra A k]
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x)
    (hm : IsUnit (ambientMatrix g ε δ)) :
    ∃ c : (σ ⊕ ρ) ↪ (σ ⊕ ι),
      IsUnit (AdaptedMinorLocalization.rawCounit A E π g ε hdiv
        (aeval (presentation P.toPresentation π g).val
          (bareMinor (presentation P.toPresentation π g) c))) := by
  classical
  let q := AdaptedMinorLocalization.rawCounit A E π g ε hdiv
  let fk : E →ₐ[A] k := (Algebra.ofId A k).comp ε
  let qk : AffineDilatation.Presentation A E π g →ₐ[A] k := (Algebra.ofId A k).comp q
  have hq : qk.comp (AffineDilatation.baseMap A E π g) = fk := by
    ext x
    exact congrArg (algebraMap A k) (AdaptedMinorLocalization.rawCounit_coefficient A E π g ε hdiv x)
  have hmk : IsUnit (ambientMatrix g fk δ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    let M : Matrix σ σ A := ambientMatrix g ε δ
    have he : (algebraMap A k) M.det = ((algebraMap A k).mapMatrix M).det :=
      RingHom.map_det (algebraMap A k) M
    exact he ▸ (((Matrix.isUnit_iff_isUnit_det _).mp hm).map (algebraMap A k))
  have hi := evaluatedRows_independent P π g fk δ qk hq hmk
  obtain ⟨c, hc⟩ := JacobianSeparation.finite_rows_minor _ hi
  refine ⟨c, hreflect _ ?_⟩
  have he := bareMinor_eval (presentation P.toPresentation π g) c qk
  exact he.trans_ne hc

end LocalDensityMass.LiteralDividedPresentation

namespace LocalDensityMass.CompleteJacobianChart
open MvPolynomial
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
variable {ι ρ : Type*} [Finite ι] [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι)

/-- The complete relation family is equipped with the chosen bare columns. -/
def prePresentation : Algebra.PreSubmersivePresentation A R ι ρ :=
  { toPresentation := Q, map := c, map_inj := c.injective }

omit [Finite ι] in
/-- The presubmersive determinant is the full polynomial minor. -/
theorem prePresentation_jacobian : (prePresentation Q c).jacobian =
    aeval Q.val (LiteralDividedPresentation.bareMinor Q c) := by
  let M : Matrix ρ ρ (MvPolynomial ι A) := Matrix.of (fun i j => pderiv (c j) (Q.relation i))
  have h : (prePresentation Q c).jacobiMatrix = Mᵀ := by
    ext i j
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    rfl
  have he : (prePresentation Q c).jacobiMatrix.det = M.det :=
    (congrArg Matrix.det h).trans (Matrix.det_transpose M)
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Algebra.Generators.algebraMap_apply]
  exact congrArg (aeval Q.val) he

abbrev Open := Localization.Away (aeval Q.val (LiteralDividedPresentation.bareMinor Q c))

/-- The real minor-inverse equation is retained in the submersive presentation,
together with ALL old and new relations. -/
def presentation : Algebra.SubmersivePresentation A (Open Q c) (Unit ⊕ ι) (Unit ⊕ ρ) := by
  let P := prePresentation Q c
  let Δ := aeval Q.val (LiteralDividedPresentation.bareMinor Q c)
  let L := Algebra.PreSubmersivePresentation.localizationAway (Open Q c) Δ
  refine { toPreSubmersivePresentation := L.comp P, jacobian_isUnit := ?_ }
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  have hp : P.jacobian = Δ := prePresentation_jacobian Q c
  have hl : L.jacobian = algebraMap R (Open Q c) Δ :=
    Algebra.PreSubmersivePresentation.localizationAway_jacobian _
  rw [hp, hl]
  exact (IsLocalization.Away.algebraMap_isUnit Δ).mul
    (IsLocalization.Away.algebraMap_isUnit Δ)

theorem smooth : Algebra.Smooth A (Open Q c) := by
  letI := (presentation Q c).isStandardSmooth
  infer_instance

/-- The localized coordinate differentials form a basis. -/
def differentialBasis : Module.Basis
    ((Set.range (presentation Q c).map)ᶜ : Set (Unit ⊕ ι)) (Open Q c) Ω[Open Q c⁄A] :=
  (presentation Q c).basisKaehler

omit [Finite ι] in
theorem differentialBasis_apply
    (i : ((Set.range (presentation Q c).map)ᶜ : Set (Unit ⊕ ι))) :
    differentialBasis Q c i = KaehlerDifferential.D A (Open Q c) ((presentation Q c).val i) :=
  (presentation Q c).basisKaehler_apply i

variable (ε : R →ₐ[A] A)
  (hε : IsUnit (ε (aeval Q.val (LiteralDividedPresentation.bareMinor Q c))))

/-- The derived unit point value extends the raw identity to this open. -/
def counit : Open Q c →ₐ[A] A :=
  DilatationLocalization.awayPoint A R _ (Open Q c) ε hε

omit [Finite ι] in
theorem counit_coefficient (x : R) : counit Q c ε hε (algebraMap R (Open Q c) x) = ε x :=
  DilatationLocalization.awayPoint_apply A R _ (Open Q c) ε hε x

/-- Concrete smooth chart data, without a supplied smoothness certificate. -/
def Conclusion : Prop :=
  Algebra.Smooth A (Open Q c) ∧
    (∀ x : R, counit Q c ε hε (algebraMap R (Open Q c) x) = ε x) ∧
    (∀ i : ((Set.range (presentation Q c).map)ᶜ : Set (Unit ⊕ ι)),
      differentialBasis Q c i = KaehlerDifferential.D A (Open Q c) ((presentation Q c).val i))

theorem conclusion : Conclusion Q c ε hε :=
  ⟨smooth Q c, counit_coefficient Q c ε hε, differentialBasis_apply Q c⟩


variable [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

abbrev SaturatedOpen := Localization.Away (FlatClosure.quotientMap A F R
  (aeval Q.val (LiteralDividedPresentation.bareMinor Q c)))

/-- The real scalar-torsion quotient map localized at the full bare minor. -/
def saturationMap : Open Q c →ₐ[A] SaturatedOpen Q c F :=
  IsLocalization.Away.mapₐ (Open Q c) (SaturatedOpen Q c F) (FlatClosure.quotientMap A F R)
    (aeval Q.val (LiteralDividedPresentation.bareMinor Q c))

omit [Finite ι] [IsDomain A] [IsFractionRing A F] in
theorem saturationMap_coefficient (x : R) :
    saturationMap Q c F (algebraMap R (Open Q c) x) =
      algebraMap (FlatClosure.Ring A F R) (SaturatedOpen Q c F) (FlatClosure.quotientMap A F R x) := by
  change IsLocalization.Away.map (Open Q c) (SaturatedOpen Q c F) (FlatClosure.quotientMap A F R).toRingHom
    (aeval Q.val (LiteralDividedPresentation.bareMinor Q c))
    (algebraMap R (Open Q c) x) = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

omit [Finite ι] [IsDomain A] [IsFractionRing A F] in
theorem saturationMap_surjective : Function.Surjective (saturationMap Q c F) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective
    (aeval Q.val (LiteralDividedPresentation.bareMinor Q c)) (FlatClosure.quotientMap_surjective A F R)

omit [Finite ι] [IsDomain A] [IsFractionRing A F] in
/-- The complete localized kernel is computed before using smoothness. -/
theorem saturationMap_kernel : RingHom.ker (saturationMap Q c F).toRingHom =
    (FlatClosure.ideal A F R).map (algebraMap R (Open Q c)) := by
  have hk : RingHom.ker (FlatClosure.quotientMap A F R).toRingHom = FlatClosure.ideal A F R := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have h := LocalizedCenterRelations.kernel_eq_map (FlatClosure.quotientMap A F R).toRingHom
    (aeval Q.val (LiteralDividedPresentation.bareMinor Q c)) (Open Q c) (SaturatedOpen Q c F)
    (saturationMap Q c F).toRingHom (saturationMap_coefficient Q c F)
  exact h.trans (congrArg (Ideal.map (algebraMap R (Open Q c))) hk)

/-- Derived smoothness makes exactly this raw open torsion-free, so its saturation comparison is an isomorphism. No raw-flatness witness is supplied. -/
def saturationEquiv : Open Q c ≃ₐ[A] SaturatedOpen Q c F := by
  letI := smooth Q c
  letI : Module.Flat A (Open Q c) := Algebra.Smooth.flat A (Open Q c)
  letI : Module.IsTorsionFree A (Open Q c) := FlatClosure.torsionFree_of_flat A
  refine AlgEquiv.ofBijective (saturationMap Q c F) ⟨?_, saturationMap_surjective Q c F⟩
  apply (RingHom.injective_iff_ker_eq_bot (saturationMap Q c F).toRingHom).mpr
  rw [saturationMap_kernel]
  apply le_antisymm _ bot_le
  apply Ideal.map_le_iff_le_comap.mpr
  exact FlatClosure.ideal_le_ker A F R (Algebra.algHom A R (Open Q c))

theorem saturationEquiv_coefficient (x : R) :
    saturationEquiv Q c F (algebraMap R (Open Q c) x) =
      algebraMap (FlatClosure.Ring A F R) (SaturatedOpen Q c F) (FlatClosure.quotientMap A F R x) :=
  saturationMap_coefficient Q c F x

/-- All relations, including the minor inverse, give a submersive presentation
of the saturated open through the proved comparison. -/
def saturatedPresentation : Algebra.SubmersivePresentation A (SaturatedOpen Q c F)
    (Unit ⊕ ι) (Unit ⊕ ρ) :=
  (presentation Q c).ofAlgEquiv (saturationEquiv Q c F)

theorem saturated_smooth : Algebra.Smooth A (SaturatedOpen Q c F) := by
  letI := smooth Q c
  exact Algebra.Smooth.of_equiv (saturationEquiv Q c F)

end LocalDensityMass.CompleteJacobianChart
namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def fullJacobianCenterClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def fullJacobianCenterClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def fullJacobianCenterClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def fullJacobianCenterClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance fullJacobianCenterClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def fullJacobianCenterQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def fullJacobianCenterAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def fullJacobianCenterCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def fullJacobianCenterCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def fullJacobianCenterCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def fullJacobianCenterCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def fullJacobianCenterCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def fullJacobianCenterCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def fullJacobianCenterCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra


variable [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

local instance fullJacobianDividedCommRing (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    CommRing (FullDividedFinal G a c k F π hπ u v) :=
  inferInstanceAs (CommRing (Localization.Away (dividedFinalDenominator G a c k F π hπ u v)))

local instance fullJacobianDividedAlgebra (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    Algebra A (FullDividedFinal G a c k F π hπ u v) :=
  inferInstanceAs (Algebra A (Localization.Away (dividedFinalDenominator G a c k F π hπ u v)))

/-- The full-generator divided chart at the derived full raw minor image. -/
abbrev FullJacobianOpen (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))))) :=
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  Localization.Away (selectedFinalEquiv G a c k F π hπ u v j he
    (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j)
      (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull))))

/-- Derived raw submersivity removes its localized scalar torsion and gives the
full divided comparison, retaining all raw coordinates. -/
def fullJacobianEquiv (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))))) :
    CompleteJacobianChart.Open (rawPolynomialPresentation G a c u v π
      (selectedFinalEquations G a c k u v j)) cfull ≃ₐ[A]
      FullJacobianOpen G a c k F π hπ u v j he cfull :=
  (CompleteJacobianChart.saturationEquiv _ cfull F).trans
    (SaturatedCenterComparison.awayEquiv A (selectedFinalEquiv G a c k F π hπ u v j he) _)

theorem fullJacobianEquiv_coefficient (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))))
    (x : AffineDilatation.Presentation A (Localization.Away v) π
      (selectedFinalEquations G a c k u v j)) :
    fullJacobianEquiv G a c k F π hπ u v j he cfull (algebraMap _ _ x) =
      algebraMap (FullDividedFinal G a c k F π hπ u v) _
        (selectedFinalEquiv G a c k F π hπ u v j he
          (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j) x)) := by
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let e := selectedFinalEquiv G a c k F π hπ u v j he
  let Δ := AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j)
    (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull))
  exact (congrArg (SaturatedCenterComparison.awayEquiv A e Δ)
    (CompleteJacobianChart.saturationEquiv_coefficient P cfull F x)).trans
    (SaturatedCenterComparison.awayEquiv_coefficient A e Δ _)

/-- A submersive presentation of same full divided identity open,
including every old equation, u/v inverse, selected relation and minor inverse. -/
def fullJacobianPresentation (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))))) :
    Algebra.SubmersivePresentation A (FullJacobianOpen G a c k F π hπ u v j he cfull)
      (Unit ⊕ (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))))
      (Unit ⊕ (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s))))) :=
  (CompleteJacobianChart.presentation _ cfull).ofAlgEquiv
    (fullJacobianEquiv G a c k F π hπ u v j he cfull)

theorem fullJacobian_smooth (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))))) :
    Algebra.Smooth A (FullJacobianOpen G a c k F π hπ u v j he cfull) := by
  letI := CompleteJacobianChart.smooth
    (rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)) cfull
  exact Algebra.Smooth.of_equiv (fullJacobianEquiv G a c k F π hπ u v j he cfull)

variable [Fintype k] [Algebra.FiniteType A B]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Full bare-polynomial minor data at unit-counit witnesses, retaining
all full center and saturated comparisons. -/
def AdaptedFullJacobianNeighborhood (hk : Function.Surjective (algebraMap A k))
    (π : A) (hπ : π ≠ 0) : Prop :=
  AdaptedMinorNeighborhood G a c k F hε hk π hπ ∧
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ _hv : localCoordinates G a c k u v = 1,
    ∃ hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
    ∃ hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
        (selectedFinalEquations G a c k u v j i) = π * z,
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    ∃ cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
        (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))),
      ∃ hfull : IsUnit (εraw (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull))),
        ∃ he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
          AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j),
        CompleteJacobianChart.Conclusion P cfull εraw hfull ∧
        Algebra.Smooth A (FullJacobianOpen G a c k F π hπ u v j he cfull)

omit [Algebra.FiniteType A B] in
/-- The full bare minor follows from old submersivity and the derived ambient determinant. No full-Jacobian certificate is supplied. -/
theorem adaptedFullJacobianNeighborhood_of_polynomial
    (hk : Function.Surjective (algebraMap A k)) (π : A) (hπ : π ≠ 0)
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x)
    (h : AdaptedPolynomialNeighborhood G a c k hε hk π) :
    AdaptedFullJacobianNeighborhood G a c k F hε hk π hπ := by
  classical
  obtain ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl,
    hi, hcounit, hpoint, hcot, hbasis, hdiv, p, hp, hscalar, hs, q, hq, t, ht,
    hminor, hcoeff, hambasis⟩ := h.1
  let ε := adaptedCounit G a c hε u hu v hvunit
  let g := selectedFinalEquations G a c k u v j
  let δ := fun i => finalCoordinateDerivation G a c u v (t i)
  have hm : IsUnit (LiteralDividedPresentation.ambientMatrix g ε δ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    let M : Matrix (Fin d) (Fin d) (Localization.Away v) := Matrix.of (fun i z => δ z (g i))
    have he := RingHom.map_det ε.toRingHom M
    exact he ▸ hminor
  obtain ⟨cfull, hcfull⟩ := LiteralDividedPresentation.raw_identity_minor
    (finalPolynomialPresentation G a c u v) π g ε hdiv δ k hreflect hm
  let he := finalCenterIdeal_eq G a c k π u v j (hv.symm ▸ isUnit_one) heq
  exact ⟨adaptedMinorNeighborhood_of_polynomial G a c k F hε hk π hπ h,
    u, hu, d, j, v, hv, hvunit, hdiv, cfull, hcfull, he,
    CompleteJacobianChart.conclusion _ cfull _ hcfull,
    fullJacobian_smooth G a c k F π hπ u v j he cfull⟩

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives a full bare-polynomial minor with
unit value at the constructed raw identity point. All old relations and both
u/v inverse variables remain in its presentation. -/
theorem geometricDilatationStage_adaptedFullJacobian
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        Center.AdaptedFullJacobianNeighborhood G a c κ F hε D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedPolynomialPresentation D m
  have hu : ∀ x : A, algebraMap A κ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal, D.uniformizer_irreducible.maximalIdeal_eq,
      ← D.reduction_kernel]
    exact hx
  exact ⟨r, a, c, hε, Center.adaptedFullJacobianNeighborhood_of_polynomial G a c κ F hε
    D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero hu h⟩

end LocalDensityMass.BasedLattice
