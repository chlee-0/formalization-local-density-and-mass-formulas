import LocalDensityMass.LocalDensity.Basic.DVRCoordinateHaar

/-! Coordinate lattices and the index of the image of an integral matrix. -/

noncomputable section

open Set MeasureTheory LocalDensity LocalDensityMass.Hanke
open scoped ENat ENNReal

namespace LocalDensityMass.Manuscript.Section08

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι]

private def coordinateInclusion (A : Subring K) : (ι → A) →+ (ι → K) where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype ι] in
theorem mem_coordinateLattice (A : Subring K) (x : ι → K) :
    x ∈ dvrCoordinateLattice A ↔ ∀ i, x i ∈ A := by
  change x ∈ (⊤ : AddSubgroup (ι → A)).map (coordinateInclusion A) ↔ _
  constructor
  · rintro ⟨v, _, rfl⟩
    exact fun i => (v i).property
  · intro h
    exact ⟨fun i => ⟨x i, h i⟩, trivial, rfl⟩

theorem isOpen_coordinateLattice (A : Subring K) (hA : IsOpen (A : Set K)) :
    IsOpen (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) := by
  have h : (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) =
      ⋂ i : ι, (fun x : ι → K => x i) ⁻¹' (A : Set K) := by
    ext x
    simp [mem_coordinateLattice]
  rw [h]
  exact isOpen_iInter_of_finite fun i => hA.preimage (continuous_apply i)

variable [DecidableEq ι]

/-- The mapped lattice really is the image of the integral coordinate matrix. -/
theorem integralDerivative_index (A : Subring K) [IsDiscreteValuationRing A]
    [Finite (IsLocalRing.ResidueField A)] (D : (ι → K) ≃L[K] (ι → K))
    (C : Matrix ι ι A) (hC : ∀ i j, (C i j : K) = LinearMap.toMatrix' D.toLinearMap i j) :
    let P : AddSubgroup (ι → K) := dvrCoordinateLattice A
    let U := P.map D.toLinearEquiv.toAddEquiv.toAddMonoidHom
    U ≤ P ∧ U.relIndex P =
      LocalDensityMass.Hanke.DVR.q A ^ (IsDiscreteValuationRing.addVal A C.det).toNat := by
  classical
  dsimp only
  let a : (ι → A) →+ (ι → K) := coordinateInclusion A
  let f : (ι → A) →ₗ[A] (ι → A) := Matrix.toLin' C
  have ha : Function.Injective a := by
    intro x y h
    exact funext fun i => Subtype.ext (congrFun h i)
  have hcomm : D.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp a = a.comp f.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    funext i
    change D (a x) i = ((C.mulVec x i : A) : K)
    have hv := congrFun (LinearMap.toMatrix'_mulVec D.toLinearMap (a x)) i
    have hv' : D (a x) i = (LinearMap.toMatrix' D.toLinearMap).mulVec (a x) i := hv.symm
    rw [hv']
    simp only [Matrix.mulVec, dotProduct]
    change _ = (A.subtype (∑ j, C i j * x j))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hC]; rfl
  have hf : Function.Injective f := by
    intro x y h
    apply ha
    apply D.injective
    exact ((DFunLike.congr_fun hcomm x).trans (congrArg a h)).trans
      (DFunLike.congr_fun hcomm y).symm
  have hrange : (⊤ : AddSubgroup (ι → A)).map f.toAddMonoidHom =
      (LinearMap.range f).toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨y, _, h⟩
      exact ⟨y, h⟩
    · rintro ⟨y, h⟩
      exact ⟨y, trivial, h⟩
  let P : AddSubgroup (ι → K) := dvrCoordinateLattice A
  let U := P.map D.toLinearEquiv.toAddEquiv.toAddMonoidHom
  have hU : U = (LinearMap.range f).toAddSubgroup.map a := by
    change ((⊤ : AddSubgroup (ι → A)).map a).map _ = _
    rw [AddSubgroup.map_map, hcomm, ← AddSubgroup.map_map, hrange]
  change U ≤ P ∧ _
  refine ⟨?_, ?_⟩
  · rw [hU]
    exact AddSubgroup.map_mono le_top
  · change U.relIndex ((⊤ : AddSubgroup (ι → A)).map a) = _
    rw [hU, AddSubgroup.relIndex_map_map_of_injective _ _ ha, AddSubgroup.relIndex_top_right]
    change Nat.card ((ι → A) ⧸ LinearMap.range f) = _
    rw [card_quotient_range_eq_q_pow_det (Pi.basisFun A ι) (Pi.basisFun A ι) f hf]
    have hmatrix : LinearMap.toMatrix (Pi.basisFun A ι) (Pi.basisFun A ι) f = C :=
      LinearMap.toMatrix'_toLin' C
    rw [hmatrix]

end LocalDensityMass.Manuscript.Section08
