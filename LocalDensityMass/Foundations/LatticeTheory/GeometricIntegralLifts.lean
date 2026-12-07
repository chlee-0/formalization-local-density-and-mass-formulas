import LocalDensityMass.Foundations.GroupSchemes.DyadicResidueIdentificationBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.IntegralComponentGeneration
import LocalDensityMass.Geometry.Smoothening.SmoothFiniteResiduePointLifting

/-! Whole finite-field descent and local finite étale integral lifts of
geometric points. Unramified Wall/canonical-lattice comparison
remains separate from existence of these full-coordinate lifts. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass
universe u

/-- Finite algebra generators put every point coefficient in one finite
intermediate field, not only its scalar-action support or component label. -/
theorem finiteType_point_finite_field {A k R K : Type u}
    [CommRing A] [Field k] [CommRing R] [Field K]
    [Algebra A k] [Algebra A R] [Algebra A K] [Algebra k K] [IsScalarTower A k K]
    [Algebra.FiniteType A R] [Algebra.IsAlgebraic k K] (f : R →ₐ[A] K) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧ ∀ r, f r ∈ E := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := A) (A := R)
  let E := IntermediateField.adjoin k (↑(s.image f) : Set K)
  have hE : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let S : Subalgebra A K := E.toSubalgebra.restrictScalars A
  have hg : Algebra.adjoin A (s : Set R) ≤ S.comap f := by
    apply Algebra.adjoin_le
    intro r hr
    exact IntermediateField.subset_adjoin k _ (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
  refine ⟨E,hE,?_⟩
  intro r
  exact hg (by rw [hs]; trivial)


namespace BasedLattice
open IsLocalRing Polynomial NaiveOrthogonal AffineEtaleReduction
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- A full integral coordinate map gives its proper old-closure point. -/
def integralLiftGeometricPoint (m : ℕ) (S : Type u) [CommRing S] [Algebra A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (S →ₐ[A] AlgebraicClosure κ) → ((L.geometricDilatationStage D m).carrier →ₐ[A] S) →
      ComponentPointGroup.Points (L.geometricModelGroup D m) := by
  intro ρ g
  exact Over.homMk (geometricAlgebraPoint D _ S ρ g)
    (geometricAlgebraPoint_snd D _ S ρ g)

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Every old source coefficient is the full reduction, with no
receiving smoothness, locality, flatness or reducedness premise. -/
theorem integralLiftGeometricPoint_coordinates (m : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ) (g : (L.geometricDilatationStage D m).carrier →ₐ[A] S),
      L.geometricPointCoordinates D m (L.integralLiftGeometricPoint D m S ρ g)=ρ.comp g := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ g
  have hp : ScalarFiber.pointToBase (geometricResidueMap (A := A) D)
      (affine (A := A) (L.geometricDilatationStage D m).carrier)
      (L.integralLiftGeometricPoint D m S ρ g)=affineMap (ρ.comp g) := by
    apply Over.OverMorphism.ext
    exact geometricAlgebraPoint_fst D _ S ρ g
  change coordinates _ (ScalarFiber.pointToBase (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)
    (L.integralLiftGeometricPoint D m S ρ g))=_
  rw [hp,coordinates_affineMap]

/-- Every terminal geometric point lifts in a constructed LOCAL finite
étale complete DVR, with the whole coordinate map and exact kernel.
No finite-field/integral-model/point-lift certificate is supplied. -/
theorem geometricCoordinates_integral_lift (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ x : (L.geometricDilatationStage D m).carrier →ₐ[A] AlgebraicClosure κ,
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧ Algebra.Etale A (AdjoinRoot p) ∧
      ∃ hl : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
      letI := hl; letI := hd;
      IsDiscreteValuationRing (AdjoinRoot p) ∧
      IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) ∧
      ∃ ρ : AdjoinRoot p →ₐ[A] AlgebraicClosure κ,
        RingHom.ker ρ.toRingHom=maximalIdeal (AdjoinRoot p) ∧
        ∃ g : (L.geometricDilatationStage D m).carrier →ₐ[A] AdjoinRoot p, ρ.comp g=x := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A κ := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  obtain ⟨E,hE,hx⟩ := finiteType_point_finite_field (k := κ) x
  letI := hE
  letI : Finite E := Module.finite_of_finite κ
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : Algebra (ResidueField A) E :=
    ((algebraMap κ E).comp D.residueFieldAlgEquiv.toRingHom).toAlgebra
  letI : IsScalarTower A (ResidueField A) E := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap κ E (D.reduction a)=algebraMap κ E (D.residueFieldAlgEquiv (residue A a))
    rw [D.residueFieldAlgEquiv_residue])
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : (L.geometricDilatationStage D m).carrier →ₐ[A] E :=
    { toFun := fun r => ⟨x r,hx r⟩
      map_zero' := Subtype.ext (map_zero x)
      map_one' := Subtype.ext (map_one x)
      map_add' := fun r s => Subtype.ext (map_add x r s)
      map_mul' := fun r s => Subtype.ext (map_mul x r s)
      commutes' := fun a => Subtype.ext (x.commutes a) }
  obtain ⟨p,hp,hf,he,ρ,hρ,hker,g,hg⟩ := L.geometricDilatationStage_finiteResiduePoint_lift D m hm f
  letI := hf
  letI := he
  let J := (maximalIdeal A).map (algebraMap A (AdjoinRoot p))
  letI : IsAdicComplete J (AdjoinRoot p) := FiniteEtaleIdempotents.etaleAdicComplete
  letI : IsLocalRing (AdjoinRoot p) := FiniteEtaleDecomposition.local_of_field_map ρ.toRingHom hρ
    (hker ▸ (HenselianRing.jac (R := AdjoinRoot p) (I := J)).trans_eq
      (Ideal.jacobson_bot (R := AdjoinRoot p)).symm)
  letI : IsDomain (AdjoinRoot p) := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing (AdjoinRoot p) := LocalEtaleResidue.localDVR (A := A)
  have hc : IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) :=
    SmoothEtalePointLifting.maximalIdeal_complete (A := A)
  have hmax : RingHom.ker ρ.toRingHom=maximalIdeal (AdjoinRoot p) := by
    apply Ideal.IsMaximal.eq_of_le
    · exact RingHom.ker_isMaximal_of_surjective ρ.toRingHom hρ
    · exact (maximalIdeal.isMaximal (AdjoinRoot p)).ne_top
    · exact le_maximalIdeal (RingHom.ker_ne_top ρ.toRingHom)
  let inclusion : E →ₐ[A] AlgebraicClosure κ := E.val.restrictScalars A
  refine ⟨p,hp,hf,he,inferInstance,inferInstance,inferInstance,hc,inclusion.comp ρ,?_,g,?_⟩
  · rw [← hmax]
    ext r
    change inclusion (ρ r)=0 ↔ ρ r=0
    exact map_eq_zero_iff _ inclusion.injective
  · rw [AlgHom.comp_assoc,hg]
    rfl

/-- Every geometric group point is recovered ENTIRELY from a constructed
local finite étale integral lift, not just its selected matrix entries or class. -/
theorem geometricGroupPoint_integral_lift (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ z : ComponentPointGroup.Points (L.geometricModelGroup D m),
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧ Algebra.Etale A (AdjoinRoot p) ∧
      ∃ hl : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
      letI := hl; letI := hd;
      IsDiscreteValuationRing (AdjoinRoot p) ∧
      IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) ∧
      ∃ ρ : AdjoinRoot p →ₐ[A] AlgebraicClosure κ,
        RingHom.ker ρ.toRingHom=maximalIdeal (AdjoinRoot p) ∧
        ∃ g : (L.geometricDilatationStage D m).carrier →ₐ[A] AdjoinRoot p,
          L.integralLiftGeometricPoint D m (AdjoinRoot p) ρ g=z := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro z
  obtain ⟨p,hp,hf,he,hl,hd,hD,hc,ρ,hker,g,hg⟩ :=
    L.geometricCoordinates_integral_lift D m hm (L.geometricPointCoordinates D m z)
  letI := hl
  letI := hd
  refine ⟨p,hp,hf,he,hl,hd,hD,hc,ρ,hker,g,?_⟩
  apply L.geometricPointCoordinates_injective D m
  rw [integralLiftGeometricPoint_coordinates,hg]

/-- Every component has such a full integral representative. This is
coverage by finite étale extensions, not coverage by A-points. -/
theorem component_finiteEtaleIntegral_lift (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ c : L.geometricComponentGroup D m,
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧ Algebra.Etale A (AdjoinRoot p) ∧
      ∃ hl : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
      letI := hl; letI := hd;
      IsDiscreteValuationRing (AdjoinRoot p) ∧
      IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) ∧
      ∃ ρ : AdjoinRoot p →ₐ[A] AlgebraicClosure κ,
        RingHom.ker ρ.toRingHom=maximalIdeal (AdjoinRoot p) ∧
        ∃ g : (L.geometricDilatationStage D m).carrier →ₐ[A] AdjoinRoot p,
          L.componentProjection D m (L.integralLiftGeometricPoint D m (AdjoinRoot p) ρ g)=c := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.geometricGroupObject D m
  intro c
  obtain ⟨z,hz⟩ := Con.mk'_surjective c
  obtain ⟨p,hp,hf,he,hl,hd,hD,hc,ρ,hker,g,hg⟩ := L.geometricGroupPoint_integral_lift D m hm z
  letI := hl
  letI := hd
  refine ⟨p,hp,hf,he,hl,hd,hD,hc,ρ,hker,g,?_⟩
  rw [hg]
  exact hz

end BasedLattice
end LocalDensityMass
