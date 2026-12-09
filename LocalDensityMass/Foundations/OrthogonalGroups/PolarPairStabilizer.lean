import LocalDensityMass.Foundations.OrthogonalGroups.GeometricRegularOrthogonal
import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticComplementExtension
import LocalDensityMass.Lattice.GeometricHyperbolicSplitting
import Mathlib.GroupTheory.GroupAction.Basic

/-! The point-pair stabilizer in the full quadratic group.
Identity on the true plane and restriction to its true polar complement are
inverse group maps. No transitivity, chosen basis or order certificate is input. -/
noncomputable section
open Module Submodule
universe u
namespace LocalDensityMass.Quadratic
variable {K V : Type u} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

private def quadraticToPolar (Q : QuadraticForm K V) (g : orthogonalGroup Q) :
    polarIsometryGroup Q.polarBilin :=
  ⟨g.val, fun x y => by
    change QuadraticMap.polar Q (g.val x) (g.val y) = QuadraticMap.polar Q x y
    simp only [QuadraticMap.polar, ← map_add, g.property]
    rw [g.property (x+y),g.property x,g.property y]⟩

private theorem pair_fixed_span (Q : QuadraticForm K V) (e f : V)
    (g : MulAction.stabilizer (orthogonalGroup Q) (e,f)) :
    ∀ p : span K ({e,f} : Set V), g.val.val p = (p:V) := by
  have hg := MulAction.mem_stabilizer_iff.mp g.property
  change (g.val.val e,g.val.val f) = (e,f) at hg
  have he : g.val.val e = e := congrArg Prod.fst hg
  have hf : g.val.val f = f := congrArg Prod.snd hg
  intro p
  obtain ⟨a,b,hp⟩ := mem_span_pair.mp p.property
  rw [← hp,map_add,map_smul,map_smul,he,hf]

/-- A normalized polar pair gives the full-group stabilizer equivalence.
The entire summand action, full polar nondegeneracy and exact drop by two are
outputs. The pair need not be Q-zero, so every hyperbolic pair is covered. -/
theorem nondegenerate_polarPair_stabilizer_equiv [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hB : Q.polarBilin.Nondegenerate)
    (e f : V) (hef : Q.polarBilin e f = 1) :
    let P := span K ({e,f} : Set V)
    let C := LinearMap.BilinForm.orthogonal Q.polarBilin P
    ∃ E : orthogonalGroup (complementQuadratic Q C) ≃*
        MulAction.stabilizer (orthogonalGroup Q) (e,f),
      (∀ (g : orthogonalGroup (complementQuadratic Q C)) (p : P) (c : C),
        (E g).val.val ((p:V)+(c:V)) = (p:V)+(g.val c:V)) ∧
      (complementQuadratic Q C).polarBilin.Nondegenerate ∧
      finrank K C + 2 = finrank K V := by
  classical
  let P := span K ({e,f} : Set V)
  let C := LinearMap.BilinForm.orthogonal Q.polarBilin P
  obtain ⟨hPC,hCN,_⟩ := hyperbolic_pair_complement Q hB e f hef
  let ext := quadraticComplementExtensionHom Q P C hPC
    (fun p c => c.property p p.property)
  have happ (g : orthogonalGroup (complementQuadratic Q C)) (p : P) (c : C) :
      (ext g).val ((p:V)+(c:V)) = (p:V)+(g.val c:V) :=
    quadraticComplementExtensionHom_sum Q P C hPC _ g p c
  let F : orthogonalGroup (complementQuadratic Q C) →*
      MulAction.stabilizer (orthogonalGroup Q) (e,f) :=
    { toFun := fun g => ⟨ext g, by
        rw [MulAction.mem_stabilizer_iff]
        change ((ext g).val e,(ext g).val f) = (e,f)
        apply Prod.ext
        · have h := happ g ⟨e,subset_span (by simp)⟩ 0
          simpa only [ZeroMemClass.coe_zero,map_zero,add_zero] using h
        · have h := happ g ⟨f,subset_span (by simp)⟩ 0
          simpa only [ZeroMemClass.coe_zero,map_zero,add_zero] using h⟩
      map_one' := by apply Subtype.ext; exact map_one ext
      map_mul' g h := by apply Subtype.ext; exact map_mul ext g h }
  have hFc (g : orthogonalGroup (complementQuadratic Q C)) (c : C) :
      (F g).val.val (c:V) = (g.val c:V) := by
    change (ext g).val (c:V) = (g.val c:V)
    have h := happ g 0 c
    simpa only [ZeroMemClass.coe_zero,zero_add] using h
  have hinj : Function.Injective F := by
    intro g h hgh
    apply Subtype.ext
    apply LinearEquiv.ext
    intro c
    apply Subtype.ext
    have hv := congrArg (fun x : MulAction.stabilizer (orthogonalGroup Q) (e,f) =>
      x.val.val (c:V)) hgh
    rw [hFc,hFc] at hv
    exact hv
  have hsurj : Function.Surjective F := by
    intro g
    have hg := pair_fixed_span Q e f g
    let pg := quadraticToPolar Q g.val
    let rg := orthogonalRestriction Q.polarBilin P pg hg
    let qg : orthogonalGroup (complementQuadratic Q C) :=
      ⟨rg.val,fun c => g.val.property c⟩
    refine ⟨qg,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (ext qg).val = g.val.val
    exact congrArg (fun h : polarIsometryGroup Q.polarBilin => h.val)
      (extension_orthogonalRestriction Q.polarBilin (polar_isAlt Q) P hPC pg hg)
  let E := MulEquiv.ofBijective F ⟨hinj,hsurj⟩
  obtain ⟨b,hbe,hbf⟩ := exists_hyperbolic_plane_basis Q e f hef
  have hPdim : finrank K P = 2 := by
    simpa using Module.finrank_eq_card_basis b
  have hdim := Submodule.finrank_add_eq_of_isCompl hPC
  refine ⟨E,?_,hCN,?_⟩
  · exact happ
  · rw [hPdim] at hdim
    omega

/-- Cardinal equality for the stabilizer, without transitivity or a
finite-field premise. Nat.card equality comes from the group equivalence. -/
theorem nondegenerate_polarPair_stabilizer_card [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hB : Q.polarBilin.Nondegenerate)
    (e f : V) (hef : Q.polarBilin e f = 1) :
    Nat.card (MulAction.stabilizer (orthogonalGroup Q) (e,f)) =
      Nat.card (orthogonalGroup (complementQuadratic Q
        (LinearMap.BilinForm.orthogonal Q.polarBilin (span K ({e,f} : Set V))))) := by
  obtain ⟨E,_,_,_⟩ := nondegenerate_polarPair_stabilizer_equiv Q hB e f hef
  exact (Nat.card_congr E.toEquiv).symm

end LocalDensityMass.Quadratic
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same even residual full group and pair stabilizer.
The true complement's regularity and dimension are derived, with no splitness. -/
theorem density_residualEven_pairStabilizer (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0) (e f : L.Residual D i)
    (hef : letI := L.residualModule D i
      (L.residualQuadratic D i).polarBilin e f = 1) :
    letI := L.residualModule D i
    let C := LinearMap.BilinForm.orthogonal (L.residualQuadratic D i).polarBilin
      (span κ ({e,f} : Set (L.Residual D i)))
    Nat.card (MulAction.stabilizer (L.residualOrthogonalGroup D i) (e,f)) =
        Nat.card (Quadratic.orthogonalGroup
          (Quadratic.complementQuadratic (L.residualQuadratic D i) C)) ∧
      (Quadratic.complementQuadratic (L.residualQuadratic D i) C).polarBilin.Nondegenerate ∧
      finrank κ C + 2 = L.residualDimension D i := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have he : Even (finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by change L.residualDimension D i = _; omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) he
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  obtain ⟨E,_,hCN,hdim⟩ := Quadratic.nondegenerate_polarPair_stabilizer_equiv
    (L.residualQuadratic D i) hB e f hef
  exact ⟨(Nat.card_congr E.toEquiv).symm,hCN,hdim⟩

end LocalDensityMass.BasedLattice
