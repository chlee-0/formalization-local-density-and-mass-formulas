import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertPivot

/-! The whole pivot quotient in inversion coordinates.
This affine quotient is not yet identified with a pivot open of the flag Scheme. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.SchubertPivot
universe u
variable (R : Type u) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))

/-- Literal surviving strict lower entries. -/
abbrev inversionIndex := {ij : lowerIndex n // w ij.val.1 < w ij.val.2}

/-- Kill exactly the forbidden entries, retaining the same inversion labels. -/
def retain : MvPolynomial (lowerIndex n) R →ₐ[R] MvPolynomial (inversionIndex w) R :=
  MvPolynomial.aeval (fun ij => if h : w ij.val.1 < w ij.val.2 then
    MvPolynomial.X ⟨ij,h⟩ else 0)

theorem retain_X (ij : lowerIndex n) : retain R w (MvPolynomial.X ij) =
    if h : w ij.val.1 < w ij.val.2 then MvPolynomial.X ⟨ij,h⟩ else 0 := by
  simp only [retain,MvPolynomial.aeval_X]

/-- The inversion variables include without relabeling their lower entries. -/
def insert : MvPolynomial (inversionIndex w) R →ₐ[R] MvPolynomial (lowerIndex n) R :=
  MvPolynomial.rename Subtype.val

theorem retain_insert : (retain R w).comp (insert R w) = AlgHom.id R _ := by
  ext ij
  simp [retain,insert,ij.property]

/-- The whole universal rank ideal lies in the coordinate-map kernel. -/
theorem ideal_le_ker_retain : ideal (universalLower R n) w ≤ RingHom.ker (retain R w).toRingHom := by
  rw [universal_ideal_eq,forbiddenCoordinates,Ideal.span_le]
  rintro _ ⟨ij,rfl⟩
  change retain R w (MvPolynomial.X ⟨ij.val,ij.property.1⟩) = 0
  simp [retain,not_lt_of_gt ij.property.2]

/-- Descend along the whole rank ideal, without radicalization. -/
def quotientRetain :
    (MvPolynomial (lowerIndex n) R ⧸ ideal (universalLower R n) w) →ₐ[R]
      MvPolynomial (inversionIndex w) R :=
  Ideal.Quotient.liftₐ _ (retain R w) (fun a ha => ideal_le_ker_retain R w ha)

/-- The inverse uses the quotient map and variable inclusion. -/
def quotientInsert : MvPolynomial (inversionIndex w) R →ₐ[R]
    (MvPolynomial (lowerIndex n) R ⧸ ideal (universalLower R n) w) :=
  (Ideal.Quotient.mkₐ R _).comp (insert R w)

theorem quotientRetain_mk :
    (quotientRetain R w).comp (Ideal.Quotient.mkₐ R (ideal (universalLower R n) w)) =
      retain R w := by rfl

/-- Each forbidden coordinate is zero in the same whole quotient. -/
theorem quotient_forbidden (ij : lowerIndex n) (h : w ij.val.2 < w ij.val.1) :
    Ideal.Quotient.mkₐ R (ideal (universalLower R n) w) (MvPolynomial.X ij) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [universal_ideal_eq,forbiddenCoordinates]
  exact Ideal.subset_span ⟨⟨ij.val,ij.property,h⟩,rfl⟩

theorem quotientRetain_insert :
    (quotientRetain R w).comp (quotientInsert R w) = AlgHom.id R _ := by
  rw [quotientInsert,← AlgHom.comp_assoc,quotientRetain_mk,retain_insert]

theorem quotientInsert_retain :
    (quotientInsert R w).comp (quotientRetain R w) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext
  rw [AlgHom.comp_assoc,quotientRetain_mk]
  apply MvPolynomial.algHom_ext
  intro ij
  change quotientInsert R w (retain R w (MvPolynomial.X ij)) =
    Ideal.Quotient.mkₐ R _ (MvPolynomial.X ij)
  rw [retain_X]
  by_cases h : w ij.val.1 < w ij.val.2
  · simp only [dite_eq_left h,quotientInsert,AlgHom.comp_apply,insert,MvPolynomial.rename_X]
  · have hn : w ij.val.1 ≠ w ij.val.2 := by
      intro he
      have hi := w.injective he
      exact (ne_of_lt ij.property) hi.symm
    have hf : w ij.val.2 < w ij.val.1 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)
    rw [dite_eq_right h,map_zero,quotient_forbidden R w ij hf]

/-- The whole rank quotient is the polynomial algebra on the inversion labels. -/
def quotientEquiv :
    (MvPolynomial (lowerIndex n) R ⧸ ideal (universalLower R n) w) ≃ₐ[R]
      MvPolynomial (inversionIndex w) R :=
  AlgEquiv.ofAlgHom (quotientRetain R w) (quotientInsert R w)
    (quotientRetain_insert R w) (quotientInsert_retain R w)

/-- The equivalence triangle is the retain map. -/
theorem quotientEquiv_mk :
    (quotientEquiv R w).toAlgHom.comp (Ideal.Quotient.mkₐ R (ideal (universalLower R n) w)) =
      retain R w := quotientRetain_mk R w

/-- Exact whole kernel of the concrete coordinate projection, not its radical. -/
theorem ker_retain : RingHom.ker (retain R w).toRingHom = ideal (universalLower R n) w := by
  apply le_antisymm
  · intro a ha
    change retain R w a = 0 at ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (quotientEquiv R w).injective
    change quotientRetain R w (Ideal.Quotient.mkₐ R _ a) = quotientRetain R w 0
    change retain R w a = retain R w 0
    simpa only [map_zero] using ha
  · exact ideal_le_ker_retain R w

/-- Affine receiver of the same whole pivot rank ideal. -/
abbrev quotientObject := AffineEtaleReduction.affine (A := R)
  (MvPolynomial (lowerIndex n) R ⧸ ideal (universalLower R n) w)

/-- The affine closed inclusion. -/
def quotientInclusion : quotientObject R w ⟶
    AffineEtaleReduction.affine (A := R) (MvPolynomial (lowerIndex n) R) :=
  AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ R (ideal (universalLower R n) w))

theorem quotientInclusion_closed : IsClosedImmersion (quotientInclusion R w).left :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective R _)

/-- Affine Iso, with both maps induced by the inverse algebra maps. -/
def quotientIso : quotientObject R w ≅
    AffineEtaleReduction.affine (A := R) (MvPolynomial (inversionIndex w) R) where
  hom := AffineEtaleReduction.affineMap (quotientEquiv R w).symm.toAlgHom
  inv := AffineEtaleReduction.affineMap (quotientEquiv R w).toAlgHom
  hom_inv_id := by
    rw [← AffineEtaleReduction.affineMap_comp]
    have he : (quotientEquiv R w).symm.toAlgHom.comp (quotientEquiv R w).toAlgHom =
        AlgHom.id R _ := AlgHom.ext (fun x => (quotientEquiv R w).symm_apply_apply x)
    rw [he]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  inv_hom_id := by
    rw [← AffineEtaleReduction.affineMap_comp]
    have he : (quotientEquiv R w).toAlgHom.comp (quotientEquiv R w).symm.toAlgHom =
        AlgHom.id R _ := AlgHom.ext (fun x => (quotientEquiv R w).apply_symm_apply x)
    rw [he]
    apply Over.OverMorphism.ext
    exact Spec.map_id _

/-- The affine-space parametrization has the whole inclusion triangle. -/
theorem quotientIso_triangle : (quotientIso R w).inv ≫ quotientInclusion R w =
    AffineEtaleReduction.affineMap (retain R w) := by
  rw [quotientIso,quotientInclusion,← AffineEtaleReduction.affineMap_comp,quotientEquiv_mk]

/-- Coordinate formula for the quotient equivalence. -/
theorem quotientEquiv_X (ij : lowerIndex n) :
    quotientEquiv R w (Ideal.Quotient.mkₐ R (ideal (universalLower R n) w) (MvPolynomial.X ij)) =
      if h : w ij.val.1 < w ij.val.2 then MvPolynomial.X ⟨ij,h⟩ else 0 :=
  retain_X R w ij

/-- The inverse retains the same surviving variable. -/
theorem quotientEquiv_symm_X (ij : inversionIndex w) :
    (quotientEquiv R w).symm (MvPolynomial.X ij) =
      Ideal.Quotient.mkₐ R (ideal (universalLower R n) w) (MvPolynomial.X ij.val) := by
  change quotientInsert R w (MvPolynomial.X ij) = _
  simp only [quotientInsert,AlgHom.comp_apply,insert,MvPolynomial.rename_X]

/-- The concrete affine-space coordinate projection is surjective on its coordinate ring. -/
theorem retain_surjective : Function.Surjective (retain R w) := by
  intro p
  exact ⟨insert R w p,congrArg (fun f => f p) (retain_insert R w)⟩

/-- Closedness of the inversion-coordinate parametrization. -/
theorem inversionInclusion_closed : IsClosedImmersion
    (AffineEtaleReduction.affineMap (retain R w)).left :=
  IsClosedImmersion.spec_of_surjective _ (retain_surjective R w)

/-- The same whole receiver has a unique lift on every Scheme test exactly at the old minors. -/
theorem quotient_lift_iff (X : Over (NaiveOrthogonal.Base (A := R)))
    (q : X ⟶ AffineEtaleReduction.affine (A := R) (MvPolynomial (lowerIndex n) R)) :
    (∃! z : X ⟶ quotientObject R w, z ≫ quotientInclusion R w = q) ↔
      ∀ (a b : Fin (n+1))
        (r : Fin (b.val-rankCount w a.val b.val+1) → row w a.val)
        (c : Fin (b.val-rankCount w a.val b.val+1) → column (n := n) b.val),
        (((block (universalLower R n) w a.val b.val).map
          (NaiveOrthogonal.affineOverHomEquiv _ X q).toRingHom).submatrix r c).det = 0 := by
  let A := MvPolynomial (lowerIndex n) R
  let J := ideal (universalLower R n) w
  let φ := NaiveOrthogonal.affineOverHomEquiv A X q
  have hm : J ≤ RingHom.ker φ.toRingHom ↔
      (∀ (a b : Fin (n+1))
        (r : Fin (b.val-rankCount w a.val b.val+1) → row w a.val)
        (c : Fin (b.val-rankCount w a.val b.val+1) → column (n := n) b.val),
        (((block (universalLower R n) w a.val b.val).map φ.toRingHom).submatrix r c).det = 0) := by
    dsimp only [J]
    rw [ideal_rank_formula,iSup_le_iff]
    apply forall_congr'
    intro a
    rw [iSup_le_iff]
    apply forall_congr'
    intro b
    exact DeterminantalRank.ideal_le_ker_iff φ.toRingHom _ _
  apply Iff.trans ?_ hm
  haveI := quotientInclusion_closed R w
  haveI : Mono (quotientInclusion R w) := Over.mono_of_mono_left _
  constructor
  · rintro ⟨z,hz,_⟩ a ha
    have hc := congrArg (NaiveOrthogonal.affineOverHomEquiv A X) hz
    rw [quotientInclusion,SmoothSchemeCenterFactorization.coordinates_postcompose] at hc
    change ((NaiveOrthogonal.affineOverHomEquiv (A ⧸ J) X) z).comp
      (Ideal.Quotient.mkₐ R J) = φ at hc
    change φ a = 0
    rw [← hc,AlgHom.comp_apply,show Ideal.Quotient.mkₐ R J a = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  · intro h
    let ψ := Ideal.Quotient.liftₐ J φ (fun a ha => h ha)
    let z := (NaiveOrthogonal.affineOverHomEquiv (A ⧸ J) X).symm ψ
    have hz : z ≫ quotientInclusion R w = q := by
      apply (NaiveOrthogonal.affineOverHomEquiv A X).injective
      rw [quotientInclusion,SmoothSchemeCenterFactorization.coordinates_postcompose,Equiv.apply_symm_apply]
      rfl
    exact ⟨z,hz,fun y hy => (cancel_mono (quotientInclusion R w)).mp (hy.trans hz.symm)⟩

/-- Inversion coordinates have the same unique lift criterion on all Scheme tests. -/
theorem inversion_lift_iff (X : Over (NaiveOrthogonal.Base (A := R)))
    (q : X ⟶ AffineEtaleReduction.affine (A := R) (MvPolynomial (lowerIndex n) R)) :
    (∃! z : X ⟶ AffineEtaleReduction.affine (A := R) (MvPolynomial (inversionIndex w) R),
      z ≫ AffineEtaleReduction.affineMap (retain R w) = q) ↔
      ∀ (a b : Fin (n+1))
        (r : Fin (b.val-rankCount w a.val b.val+1) → row w a.val)
        (c : Fin (b.val-rankCount w a.val b.val+1) → column (n := n) b.val),
        (((block (universalLower R n) w a.val b.val).map
          (NaiveOrthogonal.affineOverHomEquiv _ X q).toRingHom).submatrix r c).det = 0 := by
  rw [← quotient_lift_iff R w X q]
  let e := quotientIso R w
  have ht : e.inv ≫ quotientInclusion R w = AffineEtaleReduction.affineMap (retain R w) :=
    quotientIso_triangle R w
  constructor
  · rintro ⟨z,hz,hu⟩
    refine ⟨z ≫ e.inv,by simpa only [Category.assoc,ht] using hz,?_⟩
    intro y hy
    have he : y ≫ e.hom = z := hu _ (by
      simpa only [← ht,Category.assoc,Iso.hom_inv_id_assoc] using hy)
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using
      congrArg (fun t => t ≫ e.inv) he
  · rintro ⟨z,hz,hu⟩
    refine ⟨z ≫ e.hom,?_,?_⟩
    · simpa only [← ht,Category.assoc,Iso.hom_inv_id_assoc] using hz
    · intro y hy
      have he : y ≫ e.inv = z := hu _ (by simpa only [Category.assoc,ht] using hy)
      simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using
        congrArg (fun t => t ≫ e.hom) he

end LocalDensityMass.SchubertPivot
