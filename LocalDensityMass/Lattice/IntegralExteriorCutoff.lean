import LocalDensityMass.LocalDensity.Dyadic.PhysicalExterior
import LocalDensityMass.Lattice.NormGroupValuationGap

/-! Norm and exterior tail of the integral exterior cutoff. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The boundary is non-strict: B_i=A_i at i>=s_t+e. -/
theorem normLattice_eq_pairing_at_jordanBound (i : ℕ)
    (hi : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
      D.ramificationIndex ≤ i) :
    L.normLattice D.uniformizer i = L.pairingLattice D.uniformizer i := by
  apply le_antisymm (L.normLattice_le_pairingLattice _ _) ?_
  intro x hx
  refine ⟨hx, ?_⟩
  have hs := L.pairingLattice_scaleIdeal_le_of_scaleBound D i (by
    rw [← L.jordanScaleBound_eq_modularScaleBound]
    omega)
  have hd := Ideal.mem_span_singleton.mp
    (hs (L.pairing_mem_scaleIdeal _ ⟨x,hx⟩ ⟨x,hx⟩))
  change 2 * D.uniformizer ^ i ∣ L.Q x
  apply dvd_trans ?_ hd
  rw [D.two_eq,mul_assoc,← pow_add]
  exact (D.twoUnit.isUnit.mul_left_dvd).mpr
    (pow_dvd_pow D.uniformizer (by omega))

/-- Same pairing lattice rescales above the largest block scale. -/
theorem pairingLattice_succ_eq_scalar (i : ℕ)
    (hi : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible ≤ i) :
    L.pairingLattice D.uniformizer (i+1) =
      L.scalarLattice (L.pairingLattice D.uniformizer i) D.uniformizer := by
  let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
  have hb (j : J.index) : J.scale j ≤ i := by
    have h := J.decomposition.scale_le_largest J.scale j
    have hm : L.modularScaleBound D.uniformizer D.uniformizer_irreducible ≤ i := by
      rwa [← L.jordanScaleBound_eq_modularScaleBound]
    exact le_trans h hm
  rw [L.pairingLattice_finiteModular D.uniformizer D.uniformizer_irreducible (i+1),
    L.pairingLattice_finiteModular D.uniformizer D.uniformizer_irreducible i]
  change (⨆ j, L.scalarLattice (J.decomposition.blockRange j)
    (D.uniformizer^((i+1)-J.scale j))) =
      (⨆ j, L.scalarLattice (J.decomposition.blockRange j)
        (D.uniformizer^(i-J.scale j))).map
        (D.uniformizer • (LinearMap.id : (Fin n → A) →ₗ[A] (Fin n → A)))
  rw [Submodule.map_iSup]
  congr 1
  funext j
  have he : (i+1)-J.scale j = (i-J.scale j)+1 := by have := hb j;omega
  rw [he,pow_succ]
  unfold scalarLattice
  rw [← Submodule.map_comp]
  congr 1
  ext x a
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

/-- Source B_(i+1)=pi B_i,at the exact largest-scale+e boundary. -/
theorem normLattice_succ_eq_scalar (i : ℕ)
    (hi : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
      D.ramificationIndex ≤ i) :
    L.normLattice D.uniformizer (i+1) =
      L.scalarLattice (L.normLattice D.uniformizer i) D.uniformizer := by
  rw [L.normLattice_eq_pairing_at_jordanBound D (i+1) (by omega),
    L.normLattice_eq_pairing_at_jordanBound D i hi]
  exact L.pairingLattice_succ_eq_scalar D i (by omega)


private theorem wedge_smul_both (a : F) (v w : Fin n → F) :
    exteriorPower.ιMulti F 2 ![a • v,a • w] =
      (a*a) • exteriorPower.ιMulti F 2 ![v,w] := by
  rw [(exteriorPower.ιMulti F 2).map_vecCons_smul]
  have h := ((exteriorPower.ιMulti F 2).curryLeft v).map_vecCons_smul ![] a w
  have hw : exteriorPower.ιMulti F 2 ![v,a • w] =
      a • exteriorPower.ιMulti F 2 ![v,w] := by simpa using h
  rw [hw,smul_smul]

/-- Every normalized exterior tail step is contained in the previous step. -/
theorem latticeWedge_succ_le_of_jordanBound (i : ℕ)
    (hi : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
      D.ramificationIndex ≤ i) : L.latticeWedge D (i+1) ≤ L.latticeWedge D i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v,w⟩,rfl⟩
  have hvS : v.val ∈ L.scalarLattice (L.normLattice D.uniformizer i) D.uniformizer := by
    rw [← L.normLattice_succ_eq_scalar D i hi]
    exact v.property
  have hwS : w.val ∈ L.scalarLattice (L.normLattice D.uniformizer i) D.uniformizer := by
    rw [← L.normLattice_succ_eq_scalar D i hi]
    exact w.property
  obtain ⟨u,hu,hv⟩ := (L.mem_scalarLattice _ D.uniformizer v.val).mp hvS
  obtain ⟨z,hz,hw⟩ := (L.mem_scalarLattice _ D.uniformizer w.val).mp hwS
  let a := algebraMap A F D.uniformizer
  have ha : a ≠ 0 := by
    intro h
    exact D.uniformizer_irreducible.ne_zero
      ((IsFractionRing.injective A F) (by simpa only [a,map_zero] using h))
  have hcoeff : a⁻¹^(i+1)*(a*a) = a*a⁻¹^i := by
    calc
      _ = a⁻¹^i*(a⁻¹*a)*a := by rw [pow_succ];ring
      _ = a*a⁻¹^i := by rw [inv_mul_cancel₀ ha];ring
  have hvF : (fun j => algebraMap A F (v.val j)) =
      a • (fun j => algebraMap A F (u j)) := by
    rw [← hv]
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,a]
  have hwF : (fun j => algebraMap A F (w.val j)) =
      a • (fun j => algebraMap A F (z j)) := by
    rw [← hw]
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,a]
  change a⁻¹^(i+1) • exteriorPower.ιMulti F 2
    ![fun j => algebraMap A F (v.val j),fun j => algebraMap A F (w.val j)] ∈ _
  rw [hvF,hwF,wedge_smul_both,smul_smul,hcoeff]
  have hgen : a⁻¹^i • exteriorPower.ιMulti F 2
      ![fun j => algebraMap A F (u j),fun j => algebraMap A F (z j)] ∈
      L.latticeWedge D i := Submodule.subset_span ⟨(⟨u,hu⟩,⟨z,hz⟩),rfl⟩
  have hs := (L.latticeWedge D i).smul_mem D.uniformizer hgen
  rw [← algebraMap_smul F D.uniformizer,smul_smul] at hs
  exact hs

/-- Whole infinite JL equals the exact finite truncation at s_t+e. -/
theorem integralExteriorLattice_eq_cutoff :
    L.integralExteriorLattice D = L.exteriorFiltration D
      (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex) := by
  let k := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex
  have hall (i : ℕ) : L.latticeWedge D i ≤ L.exteriorFiltration D k := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i ≤ k
      · exact L.latticeWedge_le_exteriorFiltration D hi
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact (L.latticeWedge_succ_le_of_jordanBound D j (by dsimp only [k] at hi;omega)).trans
          (ih j (by omega))
  apply le_antisymm (iSup_le hall) ?_
  apply iSup_le
  intro j
  apply iSup_le
  intro _
  exact le_iSup (fun i => L.latticeWedge D i) j

end LocalDensityMass.BasedLattice
