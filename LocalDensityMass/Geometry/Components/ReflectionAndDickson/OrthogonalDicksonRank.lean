import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetry

/-! Moved-space rank under characteristic-two quadratic symmetries.
Whole quadratic preservation and true polar nondegeneracy are kept explicit. -/
noncomputable section
open Module
namespace LocalDensityMass.RankOneUpdate
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A rank-one update has the whole enlarged image if its functional
 detects an old kernel vector. -/
theorem range_eq_sup (f : V →ₗ[K] V) (v : V) (φ : V →ₗ[K] K)
    (hw : ∃ w, f w = 0 ∧ φ w ≠ 0) :
    LinearMap.range (f + φ.smulRight v) = LinearMap.range f ⊔ K ∙ v := by
  obtain ⟨w,hfw,hw⟩ := hw
  have hv : v ∈ LinearMap.range (f + φ.smulRight v) := by
    refine ⟨(φ w)⁻¹ • w,?_⟩
    rw [map_smul]
    change (φ w)⁻¹ • (f w + (φ w) • v) = v
    rw [hfw,zero_add,smul_smul,inv_mul_cancel₀ hw,one_smul]
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    exact Submodule.add_mem_sup ⟨y,rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · apply sup_le
    · rintro x ⟨y,rfl⟩
      have hh := (LinearMap.range (f + φ.smulRight v)).sub_mem
        (show (f + φ.smulRight v) y ∈ _ from ⟨y,rfl⟩)
        ((LinearMap.range (f + φ.smulRight v)).smul_mem (φ y) hv)
      simpa only [LinearMap.add_apply,LinearMap.smulRight_apply,add_sub_cancel_right] using hh
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

/-- The new image has rank exactly one larger, with no bound certificate. -/
theorem finrank_eq_add_one [FiniteDimensional K V]
    (f : V →ₗ[K] V) (v : V) (φ : V →ₗ[K] K) (hv : v ∉ LinearMap.range f)
    (hw : ∃ w, f w = 0 ∧ φ w ≠ 0) :
    finrank K (LinearMap.range (f + φ.smulRight v)) = finrank K (LinearMap.range f) + 1 := by
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (Submodule.zero_mem _)
  have hd : Disjoint (LinearMap.range f) (K ∙ v) :=
    Submodule.disjoint_span_singleton.mpr (fun h => (hv h).elim)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (K ∙ v)
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hv0] at h
  rw [range_eq_sup f v φ hw]
  exact h
end LocalDensityMass.RankOneUpdate

namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (Q : QuadraticForm K V)

/-- G-1, not an ambient matrix rank. -/
def movedMap (g : orthogonalGroup Q) : V →ₗ[K] V := g.val.toLinearMap - LinearMap.id

def movedRank (g : orthogonalGroup Q) : ℕ := finrank K (LinearMap.range (movedMap Q g))

omit [CharP K 2] in
/-- The true moved space is exactly the polar perpendicular of the fixed space. -/
theorem moved_range_eq_orthogonal (hN : Q.polarBilin.Nondegenerate) (g : orthogonalGroup Q) :
    LinearMap.range (movedMap Q g) = LinearMap.BilinForm.orthogonal Q.polarBilin (LinearMap.ker (movedMap Q g)) := by
  have hR : LinearMap.BilinForm.IsRefl Q.polarBilin :=
    fun x y h => (QuadraticMap.polar_comm Q y x).trans h
  have hle : LinearMap.range (movedMap Q g) ≤ LinearMap.BilinForm.orthogonal Q.polarBilin (LinearMap.ker (movedMap Q g)) := by
    rintro x ⟨y,rfl⟩ z hz
    have hfix : g.val z = z := sub_eq_zero.mp hz
    change QuadraticMap.polar Q z (g.val y - y) = 0
    rw [sub_eq_add_neg,QuadraticMap.polar_add_right,QuadraticMap.polar_neg_right]
    have hp := isometry_polar Q (orthogonalIsometry g) z y
    change QuadraticMap.polar Q (g.val z) (g.val y) = _ at hp
    rw [hfix] at hp
    rw [hp,add_neg_cancel]
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [LinearMap.BilinForm.finrank_orthogonal hN (LinearMap.ker (movedMap Q g))]
  have h := (movedMap Q g).finrank_range_add_finrank_ker
  omega

omit [CharP K 2] in
/-- A direction outside the moved space is detected by a fixed
 vector, from nondegenerate polar geometry. -/
theorem exists_fixed_pairing_of_not_mem (hN : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) (v : V) (hv : v ∉ LinearMap.range (movedMap Q g)) :
    ∃ w, movedMap Q g w = 0 ∧ QuadraticMap.polar Q w v ≠ 0 := by
  rw [moved_range_eq_orthogonal Q hN g] at hv
  by_contra h
  apply hv
  intro w hw
  by_contra hp
  exact h ⟨w,hw,hp⟩

omit [FiniteDimensional K V] in
/-- Whole rank-one symmetry formula after multiplication by g. -/
theorem symmetry_movedMap (g : orthogonalGroup Q) (v : V) (hv : Q v ≠ 0) :
    movedMap Q (quadraticSymmetry Q v hv * g) = movedMap Q g +
      ((Q v)⁻¹ • (Q.polarBilin.flip v).comp g.val.toLinearMap).smulRight v := by
  ext x
  change (g.val x + (QuadraticMap.polar Q (g.val x) v / Q v) • v) - x = _
  change _ = (g.val x - x) + ((Q v)⁻¹ * QuadraticMap.polar Q (g.val x) v) • v
  rw [mul_comm (Q v)⁻¹,← div_eq_mul_inv]
  abel

/-- Outside the moved space, a symmetry increases rank by one. -/
theorem symmetry_movedRank_of_not_mem (hN : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) (v : V) (hv : Q v ≠ 0)
    (hm : v ∉ LinearMap.range (movedMap Q g)) :
    movedRank Q (quadraticSymmetry Q v hv * g) = movedRank Q g + 1 := by
  rw [movedRank,symmetry_movedMap]
  apply RankOneUpdate.finrank_eq_add_one _ _ _ hm
  obtain ⟨w,hw,hp⟩ := exists_fixed_pairing_of_not_mem Q hN g v hm
  refine ⟨w,hw,?_⟩
  have hfix : g.val w = w := sub_eq_zero.mp hw
  change (Q v)⁻¹ * QuadraticMap.polar Q (g.val w) v ≠ 0
  rw [hfix]
  exact mul_ne_zero (inv_ne_zero hv) hp

/-- If the symmetry direction is already moved, a quadratic identity
 constructs a new fixed vector detecting that it is not moved after reflection. -/
theorem symmetry_direction_not_mem_after (hN : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) (v : V) (hv : Q v ≠ 0)
    (hm : v ∈ LinearMap.range (movedMap Q g)) :
    v ∉ LinearMap.range (movedMap Q (quadraticSymmetry Q v hv * g)) := by
  obtain ⟨w,hw⟩ := hm
  have hgw : g.val w = w + v := by
    change g.val w - w = v at hw
    rw [← hw]
    abel
  have hnorm : QuadraticMap.polar Q w (g.val w) = Q v := by
    have h := equal_norm_difference Q w (g.val w) (g.property w).symm
    rw [show g.val w - w = v from hw] at h
    exact h.symm
  have hpol : QuadraticMap.polar Q w v = Q v := by
    rw [hgw,QuadraticMap.polar_add_right,symmetry_polar_self,zero_add] at hnorm
    exact hnorm
  let r := quadraticSymmetry Q v hv
  have hrw : r.val w = g.val w := by
    change w + (QuadraticMap.polar Q w v / Q v) • v = g.val w
    rw [hpol,div_self hv,one_smul,hgw]
  have hrr : r * r = 1 := by
    change quadraticSymmetry Q v hv * quadraticSymmetry Q v hv = 1
    exact (congrArg (fun a : orthogonalGroup Q => a * quadraticSymmetry Q v hv)
      (quadraticSymmetry_inv Q v hv)).symm.trans (inv_mul_cancel _)
  have hsfix : (r*g).val w = w := by
    change r.val (g.val w) = w
    rw [← hrw]
    exact congrArg (fun a : orthogonalGroup Q => a.val w) hrr
  intro hin
  rw [moved_range_eq_orthogonal Q hN (r*g)] at hin
  have hz : QuadraticMap.polar Q w v = 0 := hin w (sub_eq_zero.mpr hsfix)
  exact hv (hpol.symm.trans hz)

/-- Inside the moved space, reflection decreases the true rank by one.
 The equality is additive, retaining the zero-rank boundary. -/
theorem symmetry_movedRank_of_mem (hN : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) (v : V) (hv : Q v ≠ 0)
    (hm : v ∈ LinearMap.range (movedMap Q g)) :
    movedRank Q g = movedRank Q (quadraticSymmetry Q v hv * g) + 1 := by
  let r := quadraticSymmetry Q v hv
  have h := symmetry_movedRank_of_not_mem Q hN (r*g) v hv
    (symmetry_direction_not_mem_after Q hN g v hv hm)
  have hr : r*r = 1 := by
    change quadraticSymmetry Q v hv * quadraticSymmetry Q v hv = 1
    exact (congrArg (fun a : orthogonalGroup Q => a * quadraticSymmetry Q v hv)
      (quadraticSymmetry_inv Q v hv)).symm.trans (inv_mul_cancel _)
  change movedRank Q (r*(r*g)) = movedRank Q (r*g)+1 at h
  rwa [← mul_assoc,hr,one_mul] at h

/-- A genuine quadratic symmetry always changes rank by EXACTLY one.
 No evenness or finite-field enumeration hypothesis is received. -/
theorem symmetry_movedRank (hN : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) (v : V) (hv : Q v ≠ 0) :
    movedRank Q (quadraticSymmetry Q v hv * g) = movedRank Q g + 1 ∨
      movedRank Q g = movedRank Q (quadraticSymmetry Q v hv * g) + 1 := by
  by_cases hm : v ∈ LinearMap.range (movedMap Q g)
  · exact Or.inr (symmetry_movedRank_of_mem Q hN g v hv hm)
  · exact Or.inl (symmetry_movedRank_of_not_mem Q hN g v hv hm)

end LocalDensityMass.Quadratic
