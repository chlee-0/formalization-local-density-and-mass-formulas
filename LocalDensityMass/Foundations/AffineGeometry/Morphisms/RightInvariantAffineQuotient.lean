import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! The literal right-invariant global algebra and its universal affine target.
This constructs an affine coequalizer, without asserting finite type, faithful
flatness, a group structure, or representability of the fppf coset sheaf. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.RightInvariantAffine
universe u
variable {k : Type u} [CommRing k]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
  (j : H ⟶ G)

/-- The right translation by the given subgroup map. -/
def action : G ⊗ H ⟶ G := fst G H * (snd G H ≫ j)

/-- All global functions invariant under the entire right action, including
nilpotents. This is an equalizer of global-section algebra maps. -/
def invariants : Subalgebra k (NaiveOrthogonal.globalRing G) where
  carrier := {b | NaiveOrthogonal.globalPullback (action j) b =
    NaiveOrthogonal.globalPullback (fst G H) b}
  mul_mem' hx hy := by simp only [Set.mem_setOf_eq, map_mul] at *; rw [hx, hy]
  add_mem' hx hy := by simp only [Set.mem_setOf_eq, map_add] at *; rw [hx, hy]
  algebraMap_mem' a := by simp only [Set.mem_setOf_eq, AlgHom.commutes]

/-- The affine scheme of the invariant subalgebra. -/
def object : Over (NaiveOrthogonal.Base (A := k)) :=
  AffineEtaleReduction.affine (A := k) (invariants j)

/-- The map is induced by the entire invariant-algebra inclusion. -/
def projection : G ⟶ object j :=
  (NaiveOrthogonal.affineOverHomEquiv (invariants j) G).symm (invariants j).val

theorem projection_coordinates :
    NaiveOrthogonal.affineOverHomEquiv (invariants j) G (projection j) =
      (invariants j).val :=
  (NaiveOrthogonal.affineOverHomEquiv (invariants j) G).apply_symm_apply _

/-- The whole map coequalizes right translation and first projection. -/
theorem projection_invariant : action j ≫ projection j = fst G H ≫ projection j := by
  apply (NaiveOrthogonal.affineOverHomEquiv (invariants j) (G ⊗ H)).injective
  calc
    NaiveOrthogonal.affineOverHomEquiv (invariants j) (G ⊗ H) (action j ≫ projection j) =
        (NaiveOrthogonal.globalPullback (action j)).comp (invariants j).val :=
      (NaiveOrthogonal.affineOverHomEquiv_comp (invariants j) (action j) (projection j)).trans
        (congrArg (fun q => (NaiveOrthogonal.globalPullback (action j)).comp q) (projection_coordinates j))
    _ = (NaiveOrthogonal.globalPullback (fst G H)).comp (invariants j).val :=
      AlgHom.ext (fun b => b.property)
    _ = NaiveOrthogonal.affineOverHomEquiv (invariants j) (G ⊗ H) (fst G H ≫ projection j) :=
      ((NaiveOrthogonal.affineOverHomEquiv_comp (invariants j) (fst G H) (projection j)).trans
        (congrArg (fun q => (NaiveOrthogonal.globalPullback (fst G H)).comp q) (projection_coordinates j))).symm

variable {T : Type u} [CommRing T] [Algebra k T]

/-- Every invariant map to an affine target lands coefficientwise in
the invariant subalgebra. No factor is supplied. -/
def factorAlgebra (f : G ⟶ AffineEtaleReduction.affine (A := k) T)
    (hf : action j ≫ f = fst G H ≫ f) : T →ₐ[k] invariants j where
  toFun t := ⟨NaiveOrthogonal.affineOverHomEquiv T G f t, by
    have h := congrArg (fun q => NaiveOrthogonal.affineOverHomEquiv T (G ⊗ H) q) hf
    have hc := (NaiveOrthogonal.affineOverHomEquiv_comp T (action j) f).symm.trans
      (h.trans (NaiveOrthogonal.affineOverHomEquiv_comp T (fst G H) f))
    exact congrArg (fun q : T →ₐ[k] NaiveOrthogonal.globalRing (G ⊗ H) => q t) hc⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  commutes' a := Subtype.ext (AlgHom.commutes _ a)

theorem factorAlgebra_coordinates (f : G ⟶ AffineEtaleReduction.affine (A := k) T)
    (hf : action j ≫ f = fst G H ≫ f) :
    (invariants j).val.comp (factorAlgebra j f hf) =
      NaiveOrthogonal.affineOverHomEquiv T G f := rfl

/-- Spec factor constructed from all the coefficients. -/
def factor (f : G ⟶ AffineEtaleReduction.affine (A := k) T)
    (hf : action j ≫ f = fst G H ≫ f) : object j ⟶ AffineEtaleReduction.affine (A := k) T :=
  AffineEtaleReduction.affineMap (factorAlgebra j f hf)

theorem factor_triangle (f : G ⟶ AffineEtaleReduction.affine (A := k) T)
    (hf : action j ≫ f = fst G H ≫ f) : projection j ≫ factor j f hf = f := by
  apply (NaiveOrthogonal.affineOverHomEquiv T G).injective
  exact (ComponentAffine.coordinates_spec_comp T (invariants j) G (projection j) (factorAlgebra j f hf)).trans
    ((congrArg (fun q => q.comp (factorAlgebra j f hf)) (projection_coordinates j)).trans
      (factorAlgebra_coordinates j f hf))

/-- Whole source precomposition is injective on every affine target. -/
theorem precomposition_injective : Function.Injective
    (fun q : object j ⟶ AffineEtaleReduction.affine (A := k) T => projection j ≫ q) := by
  intro q r h
  apply (AffineEtaleReduction.coordinatesEquiv T).injective
  have hq := congrArg (fun z => projection j ≫ z) (AffineEtaleReduction.affineMap_coordinates T q)
  have hr := congrArg (fun z => projection j ≫ z) (AffineEtaleReduction.affineMap_coordinates T r)
  have hc := congrArg (fun f => NaiveOrthogonal.affineOverHomEquiv T G f)
    (hq.trans (h.trans hr.symm))
  have hd := (ComponentAffine.coordinates_spec_comp T (invariants j) G (projection j)
    (AffineEtaleReduction.coordinates T q)).symm.trans
      (hc.trans (ComponentAffine.coordinates_spec_comp T (invariants j) G (projection j)
        (AffineEtaleReduction.coordinates T r)))
  rw [projection_coordinates] at hd
  apply AlgHom.ext
  intro t
  apply Subtype.ext
  exact congrArg (fun f : T →ₐ[k] NaiveOrthogonal.globalRing G => f t) hd

theorem existsUnique_factor (f : G ⟶ AffineEtaleReduction.affine (A := k) T)
    (hf : action j ≫ f = fst G H ≫ f) :
    ∃! q : object j ⟶ AffineEtaleReduction.affine (A := k) T, projection j ≫ q = f :=
  ⟨factor j f hf, factor_triangle j f hf,
    fun _ hq => precomposition_injective j (hq.trans (factor_triangle j f hf).symm)⟩

/-- Source precomposition represents precisely the invariant affine
maps, with the whole input equality and its inverse factor. -/
def homEquiv : (object j ⟶ AffineEtaleReduction.affine (A := k) T) ≃
    {f : G ⟶ AffineEtaleReduction.affine (A := k) T | action j ≫ f = fst G H ≫ f} where
  toFun q := ⟨projection j ≫ q, by
    change action j ≫ projection j ≫ q = fst G H ≫ projection j ≫ q
    rw [← Category.assoc, projection_invariant, Category.assoc]⟩
  invFun f := factor j f.val f.property
  left_inv q := precomposition_injective j (factor_triangle j _ _)
  right_inv f := Subtype.ext (factor_triangle j _ _)

/-- Target naturality is literal postcomposition on the represented maps. -/
theorem homEquiv_naturality {S : Type u} [CommRing S] [Algebra k S]
    (φ : S →ₐ[k] T) (q : object j ⟶ AffineEtaleReduction.affine (A := k) T) :
    (homEquiv j (q ≫ AffineEtaleReduction.affineMap φ)).val =
      (homEquiv j q).val ≫ AffineEtaleReduction.affineMap φ :=
  (Category.assoc _ _ _).symm

/-- No coordinates are supplied for the receiving affine scheme. -/
theorem scheme_precomposition_injective (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] : Function.Injective
      (fun q : object j ⟶ E => projection j ≫ q) := by
  intro q r h
  apply (cancel_mono (ComponentAffine.globalIso E).hom).mp
  apply precomposition_injective j
  change projection j ≫ q ≫ (ComponentAffine.globalIso E).hom =
    projection j ≫ r ≫ (ComponentAffine.globalIso E).hom
  change projection j ≫ q = projection j ≫ r at h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => z ≫ (ComponentAffine.globalIso E).hom) h).trans (Category.assoc _ _ _))

/-- Every invariant map to an arbitrary affine scheme factors uniquely;
its global coordinate algebra and inverse Γ–Spec iso are constructed internally. -/
theorem existsUnique_scheme_factor (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] (f : G ⟶ E) (hf : action j ≫ f = fst G H ≫ f) :
    ∃! q : object j ⟶ E, projection j ≫ q = f := by
  let e := ComponentAffine.globalIso E
  obtain ⟨q, hq, hu⟩ := existsUnique_factor j (f ≫ e.hom) (by
    rw [← Category.assoc, hf, Category.assoc])
  refine ⟨q ≫ e.inv, ?_, ?_⟩
  · change projection j ≫ q ≫ e.inv = f
    rw [← Category.assoc, hq, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro r hr
    have hh : r ≫ e.hom = q := hu _ (by
      change projection j ≫ r ≫ e.hom = f ≫ e.hom
      rw [← Category.assoc, hr])
    rw [← hh, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The invariant projection kills the subgroup as an entire scheme map,
with its unit section. This follows from the identity translation slice. -/
theorem subgroup_unit : j ≫ projection j =
    (1 : H ⟶ G) ≫ projection j := by
  have h := congrArg (fun q => lift (1 : H ⟶ G) (𝟙 H) ≫ q) (projection_invariant j)
  have ha : lift (1 : H ⟶ G) (𝟙 H) ≫ action j = j := by
    simp only [action, MonObj.comp_mul, ← Category.assoc, lift_fst,
      lift_snd, Category.id_comp, one_mul]
  have hp : lift (1 : H ⟶ G) (𝟙 H) ≫ fst G H = (1 : H ⟶ G) := lift_fst _ _
  simpa only [← Category.assoc, ha, hp] using h

/-- The whole right-coset equation holds on every scheme test, including
nonaffine and nonreduced tests, by the true categorical pair lift. -/
theorem projection_right_coset (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ G) (h : X ⟶ H) :
    (g * (h ≫ j)) ≫ projection j = g ≫ projection j := by
  have e := congrArg (fun q => lift g h ≫ q) (projection_invariant j)
  simpa only [← Category.assoc, action, MonObj.comp_mul, lift_fst, lift_snd] using e

/-- Ordinary group maps killing the subgroup are invariant under its entire
right translation. Group compatibility is used only for the receiving map. -/
theorem invariant_of_group_map {E : Over (NaiveOrthogonal.Base (A := k))}
    [GrpObj E] (f : G ⟶ E) [IsMonHom f] (hf : j ≫ f = 1) :
    action j ≫ f = fst G H ≫ f := by
  rw [action, MonObj.mul_comp, Category.assoc, hf, MonObj.comp_one, mul_one]

theorem existsUnique_group_map_factor {E : Over (NaiveOrthogonal.Base (A := k))}
    [GrpObj E] [IsAffine E.left] (f : G ⟶ E) [IsMonHom f] (hf : j ≫ f = 1) :
    ∃! q : object j ⟶ E, projection j ≫ q = f :=
  existsUnique_scheme_factor j E f (invariant_of_group_map j f hf)

end LocalDensityMass.RightInvariantAffine
