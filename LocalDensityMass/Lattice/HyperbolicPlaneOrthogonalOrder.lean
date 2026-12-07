import LocalDensityMass.LocalDensity.Dyadic.DensityResidualSplitHyperbolic
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! Count the full orthogonal group of xy, without inverting two. The split residual plane is an application of this base-case count. -/
noncomputable section
namespace LocalDensityMass
universe u
variable {k : Type u} [Field k]

private def planeAutomorphism (a : kˣ) (b : Bool) :
    Quadratic.orthogonalGroup
      (QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k)) :=
  ⟨{ toFun := fun x => if b then ((↑(a⁻¹) : k) * x.2, (a : k) * x.1)
                       else ((a : k) * x.1, (↑(a⁻¹) : k) * x.2)
     invFun := fun x => if b then ((↑(a⁻¹) : k) * x.2, (a : k) * x.1)
                        else ((↑(a⁻¹) : k) * x.1, (a : k) * x.2)
     left_inv := by intro x; cases b <;> ext <;> simp [mul_assoc]
     right_inv := by intro x; cases b <;> ext <;> simp [mul_assoc]
     map_add' := by intro x y; cases b <;> ext <;> simp [mul_add]
     map_smul' := by
       intro c x
       cases b <;> ext <;> simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] },
   by
     intro x
     cases b
     · change ((a : k) * x.1) * ((↑(a⁻¹) : k) * x.2) = x.1 * x.2
       calc
         _ = ((a : k) * (↑(a⁻¹) : k)) * (x.1 * x.2) := by ring
         _ = _ := by simp
     · change ((↑(a⁻¹) : k) * x.2) * ((a : k) * x.1) = x.1 * x.2
       calc
         _ = ((a : k) * (↑(a⁻¹) : k)) * (x.1 * x.2) := by ring
         _ = _ := by simp⟩

private theorem plane_columns
    (g : Quadratic.orthogonalGroup
      (QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k)))
    (x : k × k) :
    g.val x = x.1 • g.val (1, 0) + x.2 • g.val (0, 1) := by
  have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
  calc
    g.val x = g.val (x.1 • (1, 0) + x.2 • (0, 1)) := congrArg g.val hx
    _ = _ := by rw [map_add, map_smul, map_smul]

private theorem planeAutomorphism_injective :
    Function.Injective (fun p : kˣ × Bool => planeAutomorphism p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h0 := congrArg (fun g => (g.val (1, 0)).1) h
  have h1 := congrArg (fun g => (g.val (1, 0)).2) h
  cases b <;> cases d
  · exact Prod.ext (Units.ext (by simpa [planeAutomorphism] using h0)) rfl
  · have hz : (a : k) = 0 := by simpa [planeAutomorphism] using h0
    exact False.elim (a.ne_zero hz)
  · have hz : (c : k) = 0 := by simpa [planeAutomorphism] using h0.symm
    exact False.elim (c.ne_zero hz)
  · exact Prod.ext (Units.ext (by simpa [planeAutomorphism] using h1)) rfl

private theorem planeAutomorphism_surjective :
    Function.Surjective (fun p : kˣ × Bool => planeAutomorphism p.1 p.2) := by
  intro g
  let u := g.val (1, 0)
  let v := g.val (0, 1)
  have hu : u.1 * u.2 = 0 := by
    simpa [u, QuadraticMap.linMulLin_apply] using g.property (1, 0)
  have hv : v.1 * v.2 = 0 := by
    simpa [v, QuadraticMap.linMulLin_apply] using g.property (0, 1)
  have hsum : (u.1 + v.1) * (u.2 + v.2) = 1 := by
    have h := g.property (1, 1)
    rw [plane_columns g (1, 1)] at h
    simpa [u, v, QuadraticMap.linMulLin_apply] using h
  have hcross : u.1 * v.2 + v.1 * u.2 = 1 := by
    calc
      u.1 * v.2 + v.1 * u.2 =
          (u.1 + v.1) * (u.2 + v.2) - u.1 * u.2 - v.1 * v.2 := by ring
      _ = 1 := by rw [hsum, hu, hv]; ring
  have hun : u ≠ 0 := by
    intro hz
    have h : ((1 : k), (0 : k)) = (0 : k × k) := g.val.injective (hz.trans (map_zero g.val).symm)
    exact one_ne_zero (congrArg Prod.fst h)
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := by
      intro hz
      apply hun
      ext <;> assumption
    have hv1 : v.1 ≠ 0 := by intro hz; simp [hu1, hz] at hcross
    have hv2 : v.2 = 0 := (mul_eq_zero.mp hv).resolve_left hv1
    have hc : v.1 = (↑((Units.mk0 u.2 hu2)⁻¹) : k) := by
      apply mul_right_cancel₀ hu2
      calc
        v.1 * u.2 = 1 := by simpa [hu1] using hcross
        _ = (↑((Units.mk0 u.2 hu2)⁻¹) : k) * u.2 := by simp [hu2]
    refine ⟨(Units.mk0 u.2 hu2, true), ?_⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rw [plane_columns g x]
    change (planeAutomorphism (Units.mk0 u.2 hu2) true).val x = x.1 • u + x.2 • v
    ext <;> simp [planeAutomorphism, hu1, hv2, hc, smul_eq_mul, mul_comm]
  · have hu2 : u.2 = 0 := (mul_eq_zero.mp hu).resolve_left hu1
    have hv2 : v.2 ≠ 0 := by intro hz; simp [hu2, hz] at hcross
    have hv1 : v.1 = 0 := (mul_eq_zero.mp hv).resolve_right hv2
    have hc : v.2 = (↑((Units.mk0 u.1 hu1)⁻¹) : k) := by
      apply mul_right_cancel₀ hu1
      calc
        v.2 * u.1 = 1 := by simpa [hu2, mul_comm] using hcross
        _ = (↑((Units.mk0 u.1 hu1)⁻¹) : k) * u.1 := by simp [hu1]
    refine ⟨(Units.mk0 u.1 hu1, false), ?_⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rw [plane_columns g x]
    change (planeAutomorphism (Units.mk0 u.1 hu1) false).val x = x.1 • u + x.2 • v
    ext <;> simp [planeAutomorphism, hu2, hv1, hc, smul_eq_mul, mul_comm]

/-- Full xy-plane order, including characteristic two and the field of two elements. -/
theorem hyperbolicPlane_orthogonal_card (k : Type u) [Field k] [Fintype k] :
    Nat.card (Quadratic.orthogonalGroup
      (QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))) =
        2 * (Nat.card k - 1) := by
  classical
  let e := Equiv.ofBijective (fun p : kˣ × Bool => planeAutomorphism p.1 p.2)
    ⟨planeAutomorphism_injective, planeAutomorphism_surjective⟩
  calc
    _ = Nat.card (kˣ × Bool) := (Nat.card_congr e).symm
    _ = _ := by rw [Nat.card_prod, Nat.card_units]; simp [Nat.card_eq_fintype_card, Nat.mul_comm]

namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The split residual plane has full group order 2(q-1), with
its regularity, dimension and normal-form maps supplied internally. -/
theorem density_residualSplitPlane_card (i : ℕ)
    (hdim : L.residualDimension D i = 2)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    Nat.card (L.residualOrthogonalGroup D i) = 2 * (Nat.card κ - 1) := by
  letI := L.residualModule D i
  have heven : L.residualDimension D i % 2 = 0 := by omega
  have hn : Nonempty ((QuadraticMap.pi (fun _ : Fin 1 =>
      QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))).IsometryEquiv
        (L.residualQuadratic D i)) := by
    have hhalf : L.residualDimension D i / 2 = 1 := by omega
    exact Eq.mp (congrArg (fun r : ℕ => Nonempty ((QuadraticMap.pi (fun _ : Fin r =>
      QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))).IsometryEquiv
        (L.residualQuadratic D i))) hhalf)
      ((L.density_residualIsSplit_iff_hyperbolicIsometry D i heven).mp hsplit)
  obtain ⟨e⟩ := hn
  let p : (QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ)).IsometryEquiv
      (QuadraticMap.pi (fun _ : Fin 1 =>
        QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))) :=
    { toLinearEquiv := (LinearEquiv.funUnique (Fin 1) κ (κ × κ)).symm
      map_app' := by intro x; simp [QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply] }
  calc
    Nat.card (L.residualOrthogonalGroup D i) =
        Nat.card (Quadratic.orthogonalGroup
          (QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))) :=
      (Nat.card_congr (p.trans e).orthogonalGroupCongr.toEquiv).symm
    _ = _ := hyperbolicPlane_orthogonal_card κ

end BasedLattice
end LocalDensityMass
