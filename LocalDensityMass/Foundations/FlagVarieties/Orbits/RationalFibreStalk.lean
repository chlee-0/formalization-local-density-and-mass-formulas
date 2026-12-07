import LocalDensityMass.Foundations.FlagVarieties.Orbits.AffineRationalFibreStalk

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u

namespace LocalDensityMass.RationalAffineNeighborhood
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {X Y : Over (NaiveOrthogonal.Base (A := k))}
  (f : X ⟶ Y) [IsAffineHom f.left]
  (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ X)

/-- An actual rational point has an actual affine target neighborhood containing its whole image. -/
theorem chart : ∃ V : Y.left.affineOpens, Set.range (a ≫ f).left ⊆ Set.range V.1.ι := by
  let y := (a ≫ f).left (UnitFibreScheme.fieldPoint (k := k))
  obtain ⟨_,⟨V,hV,rfl⟩,hy,_⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  refine ⟨⟨V,hV⟩,?_⟩
  rintro z ⟨w,rfl⟩
  have hw : w = UnitFibreScheme.fieldPoint (k := k) :=
    @Subsingleton.elim (PrimeSpectrum k) inferInstance w (UnitFibreScheme.fieldPoint (k := k))
  refine ⟨⟨y,hy⟩,?_⟩
  change y = (a ≫ f).left w
  exact (congrArg (a ≫ f).left hw).symm

/-- An open immersion identifies the actual source and receiving point stalk dimensions. -/
theorem stalk_dimension {U V : Scheme.{u}} (j : U ⟶ V) [IsOpenImmersion j] (x : U) :
    ringKrullDim (U.presheaf.stalk x) = ringKrullDim (V.presheaf.stalk (j x)) :=
  (ringKrullDim_eq_of_ringEquiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv).symm

variable [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [Flat f.left]
  {P : Scheme.{u}} (i : P ⟶ X.left) (p : P ⟶ NaiveOrthogonal.Base (A := k))
  (hp : IsPullback i p f.left (a ≫ f).left)
  (v : NaiveOrthogonal.Base (A := k) ⟶ P)
  (hi : v ≫ i = a.left) (hb : v ≫ p = 𝟙 _)

include hp hi hb in
/-- Flat local dimension addition for a nonaffine target, using its own affine neighborhood.
The whole retained fibre and its specified actual point stay unchanged. -/
theorem dimension_add :
    ringKrullDim (X.left.presheaf.stalk (a.left (UnitFibreScheme.fieldPoint (k := k)))) =
      ringKrullDim (Y.left.presheaf.stalk
        ((a ≫ f).left (UnitFibreScheme.fieldPoint (k := k)))) +
      ringKrullDim (P.presheaf.stalk (v (UnitFibreScheme.fieldPoint (k := k)))) := by
  obtain ⟨V,hV⟩ := chart f a
  let U := f.left ⁻¹ᵁ V.1
  let q := (isPullback_morphismRestrict f.left V.1).flip
  let b := IsOpenImmersion.lift V.1.ι (a ≫ f).left hV
  have hbf : b ≫ V.1.ι = (a ≫ f).left := IsOpenImmersion.lift_fac _ _ _
  let a' := q.lift a.left b hbf.symm
  have ha' : a' ≫ U.ι = a.left := q.lift_fst _ _ _
  have hab : a' ≫ (f.left ∣_ V.1) = b := q.lift_snd _ _ _
  let hpi : i ≫ f.left = (p ≫ b) ≫ V.1.ι := by
    rw [Category.assoc,hbf]; exact hp.w
  let i' := q.lift i (p ≫ b) hpi
  have hif : i' ≫ U.ι = i := q.lift_fst _ _ _
  have hib : i' ≫ (f.left ∣_ V.1) = p ≫ b := q.lift_snd _ _ _
  have hp' : IsPullback i' p (f.left ∣_ V.1) b := by
    apply IsPullback.of_right (t := q)
    · change IsPullback (i' ≫ U.ι) p f.left (b ≫ V.1.ι)
      rw [hif,hbf]; exact hp
    · exact hib
  let X' : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (U.ι ≫ X.hom)
  let Y' : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (V.1.ι ≫ Y.hom)
  let φ : X' ⟶ Y' := Over.homMk (f.left ∣_ V.1) (by
    change (f.left ∣_ V.1) ≫ (V.1.ι ≫ Y.hom) = U.ι ≫ X.hom
    rw [← Category.assoc,← q.w,Category.assoc,f.w])
  let α : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ X' := Over.homMk a' (by
    change a' ≫ (U.ι ≫ X.hom) = 𝟙 _
    rw [← Category.assoc,ha']; exact a.w)
  letI : IsAffine X'.left := V.2.preimage f.left
  letI : IsAffine Y'.left := V.2
  letI : LocallyOfFiniteType X'.hom := by dsimp [X']; infer_instance
  letI : LocallyOfFiniteType Y'.hom := by dsimp [Y']; infer_instance
  letI : Flat φ.left := by
    change Flat (f.left ∣_ V.1)
    exact MorphismProperty.of_isPullback (P := @Flat) q (inferInstanceAs (Flat f.left))
  have hpc : IsPullback i' p φ.left (α ≫ φ).left := by
    change IsPullback i' p (f.left ∣_ V.1) (a' ≫ (f.left ∣_ V.1))
    rw [hab]; exact hp'
  have hv : v ≫ i' = α.left := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,hif,hi]; exact ha'.symm
  have h := AffineRationalFibre.dimension_add α φ i' p hpc v hv hb
  have hx := stalk_dimension U.ι (a' (UnitFibreScheme.fieldPoint (k := k)))
  have hy := stalk_dimension V.1.ι ((a' ≫ (f.left ∣_ V.1))
    (UnitFibreScheme.fieldPoint (k := k)))
  have hxp : U.ι (a' (UnitFibreScheme.fieldPoint (k := k))) =
      a.left (UnitFibreScheme.fieldPoint (k := k)) := congrArg (fun z : NaiveOrthogonal.Base (A := k) ⟶ X.left =>
        z (UnitFibreScheme.fieldPoint (k := k))) ha'
  have hyp : V.1.ι ((a' ≫ (f.left ∣_ V.1)) (UnitFibreScheme.fieldPoint (k := k))) =
      (a ≫ f).left (UnitFibreScheme.fieldPoint (k := k)) := by
    rw [hab]; exact congrArg (fun z : NaiveOrthogonal.Base (A := k) ⟶ Y.left =>
      z (UnitFibreScheme.fieldPoint (k := k))) hbf
  rw [hxp] at hx
  rw [hyp] at hy
  rw [← hx, ← hy]
  exact h

end LocalDensityMass.RationalAffineNeighborhood
