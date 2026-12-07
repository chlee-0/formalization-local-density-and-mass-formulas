import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentInvariantAlgebraCore

/-! Finite scalar support and a finite normal-field factor of the
same component action. All data come from coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Entire Gamma coordinates of a geometric group point. -/
def pointCoordinates (p : ComponentPointGroup.Points (fibre (K := K) E)) :
    NaiveOrthogonal.globalRing E →ₐ[k] K :=
  AffineEtaleReduction.coordinates _
    (ScalarFiber.pointToBase (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E p ≫
      (ComponentAffine.globalIso E).hom)

omit [IsAlgClosed K] [GrpObj E] [LocallyOfFiniteType E.hom] in
/-- Both true pullback projections and all Gamma coefficients detect a point. -/
theorem pointCoordinates_injective : Function.Injective (pointCoordinates (K := K) E) := by
  intro p q h
  apply (ScalarFiber.pointsEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E).injective
  apply (cancel_mono (ComponentAffine.globalIso E).hom).mp
  apply (AffineEtaleReduction.coordinatesEquiv (A := k)
    (R := NaiveOrthogonal.globalRing E) (T := K)).injective
  exact h

omit [IsAlgClosed K] [LocallyOfFiniteType E.hom] in
/-- All coordinates follow the inverse scalar convention. -/
theorem pointCoordinates_scalar (σ : K ≃ₐ[k] K) (p : ComponentPointGroup.Points (fibre E)) :
    pointCoordinates E (pointEquiv E σ p) = σ.symm.toAlgHom.comp (pointCoordinates E p) := by
  have h : ScalarFiber.pointToBase (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E
      (pointEquiv E σ p) = AffineEtaleReduction.affineMap σ.symm.toAlgHom ≫
        ScalarFiber.pointToBase (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E p := by
    change (ScalarFiber.pointsEquiv _ E)
      ((ScalarFiber.pointsEquiv _ E).symm
        (ScalarFiber.basePointsScalarEquiv _ E (fieldIso σ) (fieldIso_base σ)
          ((ScalarFiber.pointsEquiv _ E) p))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  let q : AffineEtaleReduction.affine (A := k) K ⟶ E :=
    ScalarFiber.pointToBase (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E p
  let q' : AffineEtaleReduction.affine (A := k) K ⟶ E :=
    ScalarFiber.pointToBase (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E
      (pointEquiv E σ p)
  have h' : q' = AffineEtaleReduction.affineMap σ.symm.toAlgHom ≫ q := h
  change AffineEtaleReduction.coordinates _ (q' ≫ (ComponentAffine.globalIso E).hom) =
    σ.symm.toAlgHom.comp (AffineEtaleReduction.coordinates _ (q ≫ (ComponentAffine.globalIso E).hom))
  calc
    _ = AffineEtaleReduction.coordinates _
        ((AffineEtaleReduction.affineMap σ.symm.toAlgHom ≫ q) ≫ (ComponentAffine.globalIso E).hom) :=
      congrArg (fun z : AffineEtaleReduction.affine (A := k) K ⟶ E =>
        AffineEtaleReduction.coordinates _ (z ≫ (ComponentAffine.globalIso E).hom)) h'
    _ = AffineEtaleReduction.coordinates _
        (AffineEtaleReduction.affineMap σ.symm.toAlgHom ≫ (q ≫ (ComponentAffine.globalIso E).hom)) :=
      congrArg (AffineEtaleReduction.coordinates _) (Category.assoc _ _ _)
    _ = _ := AffineEtaleReduction.coordinates_comp _ _ _

omit [IsAlgClosed K] in
/-- Finite type supplies finite support of every entire geometric point. -/
theorem point_finite_support (p : ComponentPointGroup.Points (fibre (K := K) E)) :
    ∃ s : Finset K, ∀ σ : K ≃ₐ[k] K,
      (∀ x ∈ s, σ x = x) → pointEquiv E σ.symm p = p := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing E) := ComponentAffine.globalFiniteType E
  obtain ⟨s,hs⟩ := finiteType_point_scalar_support (pointCoordinates E p)
  refine ⟨s,fun σ hσ => ?_⟩
  apply pointCoordinates_injective E
  rw [pointCoordinates_scalar]
  exact hs σ hσ

/-- ONE finite scalar set controls every component label. -/
theorem finite_support : ∃ s : Finset K, ∀ σ : K ≃ₐ[k] K,
    (∀ x ∈ s, σ x = x) → ∀ c : Labels (K := K) E, representation E σ c = c := by
  classical
  have hp : ∀ c : Labels (K := K) E, ∃ p : ComponentPointGroup.Points (fibre E),
      ComponentPointGroup.projection (fibre E) p = c := fun c => Con.mk'_surjective c
  choose p hp using hp
  choose s hs using fun c => point_finite_support E (p c)
  refine ⟨Finset.univ.biUnion s,fun σ hσ c => ?_⟩
  rw [← hp c]
  change componentEquiv E σ.symm (ComponentPointGroup.projection _ (p c)) = _
  rw [componentEquiv_projection]
  exact congrArg (ComponentPointGroup.projection _) (hs c σ (by
    intro x hx
    exact hσ x (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ c,hx⟩)))

variable [Algebra.IsAlgebraic k K]
local instance actualClosure : IsAlgClosure k K := ⟨inferInstance,inferInstance⟩

/-- Finite intermediate field, constructed from all point supports. -/
theorem finite_field : ∃ J : IntermediateField k K, FiniteDimensional k J ∧
    ∀ σ ∈ J.fixingSubgroup, ∀ c : Labels (K := K) E, representation E σ c = c := by
  obtain ⟨s,hs⟩ := finite_support (K := K) E
  refine ⟨IntermediateField.adjoin k (s : Set K),?_,?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  · intro σ hσ
    apply hs σ
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ x
      (IntermediateField.subset_adjoin k _ hx)

def supportField : IntermediateField k K := (finite_field (K := K) E).choose
theorem supportField_finiteDimensional : FiniteDimensional k (supportField (K := K) E) :=
  (finite_field (K := K) E).choose_spec.1
theorem supportField_fixing (σ : K ≃ₐ[k] K) (hσ : σ ∈ (supportField (K := K) E).fixingSubgroup)
    (c : Labels (K := K) E) : representation E σ c = c :=
  (finite_field (K := K) E).choose_spec.2 σ hσ c

/-- Finite normal closure inside the same specified algebraic closure. -/
def normalField : IntermediateField k K := IntermediateField.normalClosure k (supportField (K := K) E) K
instance normalFieldFinite : FiniteDimensional k (normalField (K := K) E) := by
  letI := supportField_finiteDimensional (K := K) E
  exact normalClosure.is_finiteDimensional _ _ _
instance normalFieldNormal : Normal k (normalField (K := K) E) := normalClosure.normal _ _ _

theorem normalField_fixing (σ : K ≃ₐ[k] K) (hσ : σ ∈ (normalField (K := K) E).fixingSubgroup)
    (c : Labels (K := K) E) : representation E σ c = c :=
  supportField_fixing E σ (IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure _) hσ) c

def restriction : (K ≃ₐ[k] K) →* (normalField (K := K) E ≃ₐ[k] normalField (K := K) E) :=
  AlgEquiv.restrictNormalHom (normalField (K := K) E)

theorem restriction_surjective : Function.Surjective (restriction (K := K) E) :=
  AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := normalField E) K

theorem restriction_ker : (restriction (K := K) E).ker = (normalField E).fixingSubgroup :=
  IntermediateField.restrictNormalHom_ker _

/-- Genuine finite-domain representation, with the same entire LEFT action. -/
def finiteRepresentation : (normalField (K := K) E ≃ₐ[k] normalField (K := K) E) →* MulAut (Labels (K := K) E) := by
  refine MonoidHom.liftOfSurjective (restriction E) (restriction_surjective E) ⟨representation E,?_⟩
  intro σ hσ
  rw [restriction_ker] at hσ
  apply MulEquiv.ext
  intro c
  exact normalField_fixing E σ hσ c

theorem finiteRepresentation_restrict (σ : K ≃ₐ[k] K) :
    finiteRepresentation E (restriction E σ) = representation E σ := by
  simp only [finiteRepresentation,MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply]

variable [PerfectField k]
instance normalFieldGalois : IsGalois k (normalField (K := K) E) := ⟨⟩

end LocalDensityMass.ComponentGalois
