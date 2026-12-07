import LocalDensityMass.Foundations.CotangentTheory.AffineInvariantDifferential

/-! Zariski density of the finite étale reductions in the same geometric
center, and of their images in its residue contraction. These are points
of spectra, not a density or permissibility certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
variable (K : Type u) [Field K] [Algebra A K]

/-- The closed point furnished by the quotient evaluation. -/
def centerPrime (x : Lift (A := A) R K) : PrimeSpectrum (CenterRing (A := A) R K) :=
  ⟨RingHom.ker (centerPoint (A := A) R K x), RingHom.ker_isPrime _⟩

@[simp] theorem centerPrime_asIdeal (x : Lift (A := A) R K) :
    (centerPrime R K x).asIdeal = RingHom.ker (centerPoint (A := A) R K x) := rfl

/-- Scalar coordinates make the evaluation surjective, so this is a closed point. -/
theorem centerPrime_isClosed (x : Lift (A := A) R K) : IsClosed {centerPrime R K x} := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  exact RingHom.ker_isMaximal_of_surjective (centerPoint (A := A) R K x)
    (fun a => ⟨algebraMap K (CenterRing (A := A) R K) a, (centerPoint R K x).commutes a⟩)

/-- The family has zero vanishing ideal on its center quotient. -/
theorem centerPrime_vanishingIdeal :
    PrimeSpectrum.vanishingIdeal (Set.range (centerPrime (A := A) R K)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro c hc
  apply Ideal.mem_bot.mpr
  apply centerPoint_separates R K c
  intro x
  exact (PrimeSpectrum.mem_vanishingIdeal _ c).mp hc _ ⟨x, rfl⟩

/-- Finite étale reductions are Zariski dense in the same geometric center. -/
theorem centerPrime_dense : DenseRange (centerPrime (A := A) R K) := by
  rw [denseRange_iff_closure_range, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    centerPrime_vanishingIdeal, PrimeSpectrum.zeroLocus_bot]

/-- The field-valued scheme morphism realizing that center point. -/
def centerSchemePoint (x : Lift (A := A) R K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (CenterRing (A := A) R K)) :=
  Spec.map (CommRingCat.ofHom (centerPoint (A := A) R K x).toRingHom)

/-- Its image of the field's unique point is exactly the evaluation kernel. -/
@[simp] theorem centerSchemePoint_apply (x : Lift (A := A) R K) :
    centerSchemePoint R K x (⟨⊥, inferInstance⟩ : PrimeSpectrum K) = centerPrime R K x := rfl

/-- Density on the underlying space of the Spec, with scheme points. -/
theorem centerSchemePoint_dense : DenseRange (fun x : Lift (A := A) R K =>
    centerSchemePoint R K x (⟨⊥, inferInstance⟩ : PrimeSpectrum K)) := by
  change DenseRange (centerPrime (A := A) R K)
  exact centerPrime_dense R K

/-- The same reduction as a point of the entire geometric fiber. -/
def fiberPrime (x : Lift (A := A) R K) : PrimeSpectrum (FiberRing (A := A) R K) :=
  ⟨RingHom.ker (evaluation (A := A) R K x), RingHom.ker_isPrime _⟩

/-- Its exact vanishing ideal is the defining full-family ideal. -/
theorem fiberPrime_vanishingIdeal :
    PrimeSpectrum.vanishingIdeal (Set.range (fiberPrime (A := A) R K)) = ideal (A := A) R K := by
  ext r
  rw [PrimeSpectrum.mem_vanishingIdeal, mem_ideal]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    fiberPrime, RingHom.mem_ker]

/-- The closure in the ambient fiber is literally the same center's zero locus. -/
theorem fiberPrime_closure : closure (Set.range (fiberPrime (A := A) R K)) =
    PrimeSpectrum.zeroLocus (ideal (A := A) R K : Set (FiberRing (A := A) R K)) := by
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, fiberPrime_vanishingIdeal]

/-- The center embedding takes each center point to its reduction. -/
@[simp] theorem centerPrime_comap (x : Lift (A := A) R K) :
    PrimeSpectrum.comap (Ideal.Quotient.mk (ideal (A := A) R K)) (centerPrime R K x) =
      fiberPrime R K x := by
  apply PrimeSpectrum.ext
  rfl

/-- The quotient embedding recovers the geometric fiber evaluation morphism. -/
theorem centerSchemePoint_comp_quotient (x : Lift (A := A) R K) :
    centerSchemePoint R K x ≫ Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (ideal (A := A) R K))) =
        Spec.map (CommRingCat.ofHom (evaluation (A := A) R K x).toRingHom) := by
  unfold centerSchemePoint
  rw [← Spec.map_comp]
  rfl

/-- Projection to the group is the same reduction of the integral lift. -/
theorem centerSchemePoint_comp (x : Lift (A := A) R K) :
    centerSchemePoint R K x ≫ Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (ideal (A := A) R K))) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : R →ₐ[A] FiberRing (A := A) R K).toRingHom) =
            (x.reduce R).left := by
  rw [← Category.assoc, centerSchemePoint_comp_quotient, ← Spec.map_comp]
  have he : (evaluation (A := A) R K x).toRingHom.comp
      (Algebra.TensorProduct.includeRight : R →ₐ[A] FiberRing (A := A) R K).toRingHom =
        (coordinates R (x.reduce R)).toRingHom := by
    ext r
    change evaluation R K x (1 ⊗ₜ[A] r) = coordinates R (x.reduce R) r
    simp only [evaluation, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul]
  change Spec.map (CommRingCat.ofHom ((evaluation (A := A) R K x).toRingHom.comp
    (Algebra.TensorProduct.includeRight : R →ₐ[A] FiberRing (A := A) R K).toRingHom)) = _
  rw [he]
  exact congrArg (fun f => f.left) (affineMap_coordinates R (x.reduce R))

variable (k : Type u) [Field k] [Algebra A k] [Algebra k K] [IsScalarTower A k K]
local instance densityDescendedCommRing : CommRing (DescendedCenterRing (A := A) R k K) :=
  Ideal.Quotient.commRing _

/-- The geometric evaluations factor through the residue contraction.
Values remain in K. No equality with the k-valued evaluation ideal is asserted. -/
def contractedEvaluation (x : Lift (A := A) R K) : DescendedCenterRing (A := A) R k K →+* K :=
  Ideal.Quotient.lift _
    ((evaluation (A := A) R K x).toRingHom.comp (residueFiberMap (A := A) R k K).toRingHom)
    (fun _ hr => (mem_ideal (A := A) R K _).mp hr x)

@[simp] theorem contractedEvaluation_mk (x : Lift (A := A) R K)
    (r : FiberRing (A := A) R k) :
    contractedEvaluation R K k x (Ideal.Quotient.mk _ r) =
      evaluation R K x (residueFiberMap R k K r) := rfl

/-- The same lift family separates the contraction quotient, directly from its definition. -/
theorem contractedEvaluation_separates (c : DescendedCenterRing (A := A) R k K)
    (hc : ∀ x : Lift (A := A) R K, contractedEvaluation R K k x c = 0) : c = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (mem_ideal (A := A) R K _).mpr hc

/-- Image of an K-valued lift in the contracted residue spectrum. -/
def contractedPrime (x : Lift (A := A) R K) : PrimeSpectrum (DescendedCenterRing (A := A) R k K) :=
  ⟨RingHom.ker (contractedEvaluation R K k x), RingHom.ker_isPrime _⟩

/-- No nonzero contracted coordinate vanishes on all the lift images. -/
theorem contractedPrime_vanishingIdeal :
    PrimeSpectrum.vanishingIdeal (Set.range (contractedPrime (A := A) R K k)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro c hc
  apply Ideal.mem_bot.mpr
  apply contractedEvaluation_separates R K k c
  intro x
  exact (PrimeSpectrum.mem_vanishingIdeal _ c).mp hc _ ⟨x, rfl⟩

/-- The geometric lift images are dense in the contracted center. -/
theorem contractedPrime_dense : DenseRange (contractedPrime (A := A) R K k) := by
  rw [denseRange_iff_closure_range, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    contractedPrime_vanishingIdeal, PrimeSpectrum.zeroLocus_bot]

/-- Literal Spec realization of a geometric lift in the residue contraction. -/
def contractedSchemePoint (x : Lift (A := A) R K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (DescendedCenterRing (A := A) R k K)) :=
  Spec.map (CommRingCat.ofHom (contractedEvaluation R K k x))

@[simp] theorem contractedSchemePoint_apply (x : Lift (A := A) R K) :
    contractedSchemePoint R K k x (⟨⊥, inferInstance⟩ : PrimeSpectrum K) =
      contractedPrime R K k x := rfl

/-- Scheme-point images are dense on the contracted spectrum. -/
theorem contractedSchemePoint_dense : DenseRange (fun x : Lift (A := A) R K =>
    contractedSchemePoint R K k x (⟨⊥, inferInstance⟩ : PrimeSpectrum K)) := by
  change DenseRange (contractedPrime (A := A) R K k)
  exact contractedPrime_dense R K k

/-- The bundled group supplies both dense lift families. -/
theorem GroupAlgebra.centerDensity_facts (G : GroupAlgebra A) :
    DenseRange (centerPrime (A := A) G.carrier K) ∧
      DenseRange (contractedPrime (A := A) G.carrier K k) :=
  ⟨centerPrime_dense G.carrier K, contractedPrime_dense G.carrier K k⟩

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- Scalars and stage groups give dense finite étale lift images at every stage. -/
theorem geometricDilatationStage_centerDensity_facts (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    DenseRange (AffineEtaleReduction.centerPrime (A := A) G.carrier (AlgebraicClosure κ)) ∧
      DenseRange (AffineEtaleReduction.contractedPrime (A := A) G.carrier (AlgebraicClosure κ) κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact AffineEtaleReduction.GroupAlgebra.centerDensity_facts (AlgebraicClosure κ) κ
    (L.geometricDilatationStage D m)

end LocalDensityMass.BasedLattice
