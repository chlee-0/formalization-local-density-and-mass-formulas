import LocalDensityMass.LocalDensity.Dyadic.GenericPhysicalLieConjugation

/-! Conjugation of the full physical image. -/
noncomputable section
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- Every point preserves the whole physical tensor image. -/
theorem specialPoint_conjugate_physicalLieTensorRange
    (g : NaiveOrthogonal.Point L.gram Rₚ) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    let gK := NaiveOrthogonal.Point.map L.gram
      (IsScalarTower.toAlgHom A Rₚ (FractionRing Rₚ)) g
    ∀ M ∈ LinearMap.range (L.specialPhysicalLieTensorMap D m hm q hq),
      gK.inverse*M*gK.matrix ∈
        LinearMap.range (L.specialPhysicalLieTensorMap D m hm q hq) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  let K := FractionRing Rₚ
  let gK := NaiveOrthogonal.Point.map L.gram (IsScalarTower.toAlgHom A Rₚ K) g
  let Φ := L.specialPhysicalLieTensorMap D m hm q hq
  let I := LinearMap.range Φ
  let fm : Matrix (Fin n) (Fin n) F →ₗ[A] Matrix (Fin n) (Fin n) K :=
    (L.specialFractionCoefficient D m hm q hq).mapMatrix.toLinearMap
  let C : Matrix (Fin n) (Fin n) K →ₗ[Rₚ] Matrix (Fin n) (Fin n) K :=
    { toFun := fun M => gK.inverse*M*gK.matrix
      map_add' := by intro M T; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro r M; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have hfm (r : Rₚ) (z : L.integralExteriorLieImage D) :
      Φ (r ⊗ₜ[A] z) = r • fm z.val := by
    rw [L.specialPhysicalLieTensorMap_tmul]
    ext j k
    change algebraMap Rₚ K r * L.specialFractionCoefficient D m hm q hq (z.val j k) =
      r • L.specialFractionCoefficient D m hm q hq (z.val j k)
    exact (Algebra.smul_def _ _).symm
  let ψ : (⋀[F]^2 (Fin n → F)) →ₗ[A] Matrix (Fin n) (Fin n) K :=
    (C.restrictScalars A).comp (fm.comp (L.exteriorLieMap.restrictScalars A))
  have hj : L.integralExteriorLattice D ≤ (I.restrictScalars A).comap ψ := by
    change (⨆ i, L.latticeWedge D i) ≤ _
    refine iSup_le fun i => ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    change C (fm (L.exteriorLieMap
      (((algebraMap A F D.uniformizer)⁻¹^i) •
        exteriorPower.ιMulti F 2 ![fun j => algebraMap A F (v.val j),
          fun j => algebraMap A F (w.val j)]))) ∈ I
    rw [L.exteriorLieMap_scaled_wedge]
    let z : L.integralExteriorLieImage D :=
      ⟨((algebraMap A F D.uniformizer)⁻¹^i) •
        ((Matrix.vecMulVec (fun j => algebraMap A F (v.val j))
            (fun j => algebraMap A F (w.val j))-
          Matrix.vecMulVec (fun j => algebraMap A F (w.val j))
            (fun j => algebraMap A F (v.val j)))*L.gram.map (algebraMap A F)),
        L.scaledWedge_matrix_mem_integralExteriorLieImage D i v w⟩
    change C (fm z.val) ∈ I
    have hz : fm z.val = Φ ((1:Rₚ) ⊗ₜ[A] z) := by
      rw [hfm,one_smul]
    rw [hz]
    change gK.inverse*Φ ((1:Rₚ) ⊗ₜ[A] z)*gK.matrix ∈ I
    rw [L.specialPhysicalLieTensorMap_scaledWedge]
    exact L.specialPoint_conjugate_scaledWedge_mem_physicalLieTensorRange
      D m hm q hq g i v w
  have hz (z : L.integralExteriorLieImage D) : C (fm z.val) ∈ I := by
    obtain ⟨e,he,heq⟩ := Submodule.mem_map.mp z.property
    have h := hj he
    change C (fm (L.exteriorLieMap e)) ∈ I at h
    simpa only [show L.exteriorLieMap e = z.val from heq] using h
  change ∀ M ∈ I, C M ∈ I
  rintro M ⟨t,rfl⟩
  change C (Φ t) ∈ I
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using I.zero_mem
  | tmul r z =>
    rw [hfm,map_smul]
    exact I.smul_mem r (hz z)
  | add a b ha hb =>
    simpa only [map_add] using I.add_mem ha hb
end LocalDensityMass.BasedLattice
