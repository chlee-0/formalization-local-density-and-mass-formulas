import LocalDensityMass.Foundations.AffineGeometry.Points.IntegralCapturePoint
import LocalDensityMass.LocalDensity.Dyadic.Density
import Mathlib.Order.KonigLemma
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Order.Ring.Star

/-! Finite-level capture by integral formal units. No transition surjectivity. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private def choCaptureProjection (r s : ℕ) (hs : s ≤ r) :
    CongruenceRing D.uniformizer r →ₐ[A] CongruenceRing D.uniformizer s :=
  Ideal.Quotient.factorₐ A (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow D.uniformizer hs))

private theorem choCaptureProjection_self (r : ℕ) :
    choCaptureProjection D r r le_rfl = AlgHom.id A _ := by
  ext x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem choCaptureProjection_comp (r s t : ℕ) (hs : s ≤ r) (ht : t ≤ s) :
    (choCaptureProjection D s t ht).comp (choCaptureProjection D r s hs) =
      choCaptureProjection D r t (ht.trans hs) := by
  ext x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private def choCaptureGramProjection (r s : ℕ) (hs : s ≤ r)
    (g : CongruenceSolutions D L r) : CongruenceSolutions D L s :=
  ⟨g.val.map (choCaptureProjection D r s hs),by
    let f := choCaptureProjection D r s hs
    have h := congrArg (fun M => M.map f) g.property
    have hc : f ∘ (Ideal.Quotient.mk (Ideal.span {D.uniformizer^r})) =
        (Ideal.Quotient.mk (Ideal.span {D.uniformizer^s})) := by
      funext a
      rfl
    simpa only [Matrix.map_mul,Matrix.transpose_map,Matrix.map_map,hc] using h⟩

private theorem choCaptureGramProjection_self (r : ℕ) (g : CongruenceSolutions D L r) :
    choCaptureGramProjection L D r r le_rfl g = g := by
  apply Subtype.ext
  ext i j
  exact DFunLike.congr_fun (choCaptureProjection_self D r) (g.val i j)

private theorem choCaptureGramProjection_comp (r s t : ℕ) (hs : s ≤ r) (ht : t ≤ s)
    (g : CongruenceSolutions D L r) :
    choCaptureGramProjection L D s t ht (choCaptureGramProjection L D r s hs g) =
      choCaptureGramProjection L D r t (ht.trans hs) g := by
  apply Subtype.ext
  ext i j
  exact DFunLike.congr_fun (choCaptureProjection_comp D r s t hs ht) (g.val i j)

-- Image of integral formal units,including both inverse arrays.
private def choCaptureIntegralImage (s : ℕ) :
    Set (Matrix (Fin n) (Fin n) (CongruenceRing D.uniformizer s)) :=
  Set.range (fun u : L.stableTensorUnits D A =>
    (L.unitMonoidMatrix D A u.val).map
      (algebraMap A (CongruenceRing D.uniformizer s)))

private def choCaptureBad (s k : ℕ) :=
  {g : CongruenceSolutions D L (s+k) //
    (choCaptureGramProjection L D (s+k) s (Nat.le_add_right s k) g).val ∉
      choCaptureIntegralImage L D s}

private theorem choCaptureBad_finite (s k : ℕ) : Finite (choCaptureBad L D s k) := by
  letI : Finite (CongruenceRing D.uniformizer (s+k)) := D.quotient_finite (s+k)
  unfold choCaptureBad
  infer_instance

private def choCaptureBadProjection (s : ℕ) {i j : ℕ} (h : i ≤ j)
    (g : choCaptureBad L D s j) : choCaptureBad L D s i :=
  ⟨choCaptureGramProjection L D (s+j) (s+i) (Nat.add_le_add_left h s) g.val,by
    intro he
    apply g.property
    have hc := congrArg Subtype.val
      (choCaptureGramProjection_comp L D (s+j) (s+i) s
        (Nat.add_le_add_left h s) (Nat.le_add_right s i) g.val)
    rwa [hc] at he⟩

private theorem choCaptureBadProjection_self (s i : ℕ) (g : choCaptureBad L D s i) :
    choCaptureBadProjection L D s le_rfl g = g := by
  apply Subtype.ext
  exact choCaptureGramProjection_self L D (s+i) g.val

private theorem choCaptureBadProjection_comp (s : ℕ) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (g : choCaptureBad L D s k) :
    choCaptureBadProjection L D s hij (choCaptureBadProjection L D s hjk g) =
      choCaptureBadProjection L D s (hij.trans hjk) g := by
  apply Subtype.ext
  exact choCaptureGramProjection_comp L D (s+k) (s+j) (s+i)
    (Nat.add_le_add_left hjk s) (Nat.add_le_add_left hij s) g.val

private theorem choCaptureBad_chain (s : ℕ) (h : ∀ k, Nonempty (choCaptureBad L D s k)) :
    ∃ g : ∀ k, choCaptureBad L D s k,
      ∀ {i j} (hij : i ≤ j), choCaptureBadProjection L D s hij (g j) = g i := by
  letI : ∀ k, Nonempty (choCaptureBad L D s k) := h
  letI : ∀ k, Finite (choCaptureBad L D s k) := choCaptureBad_finite L D s
  exact exists_seq_forall_proj_of_forall_finite
    (choCaptureBadProjection L D s) (fun {_} a => choCaptureBadProjection_self L D s _ a)
    (fun {i j k} hij hjk a =>
      choCaptureBadProjection_comp L D s (i:=i) (j:=j) (k:=k) hij hjk a)
    (fun _ _ => Set.toFinite _)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

private theorem choCaptureScalarLimit (s : ℕ)
    (x : ∀ k, CongruenceRing D.uniformizer (s+k))
    (hx : ∀ {i j} (hij : i ≤ j),
      choCaptureProjection D (s+j) (s+i) (Nat.add_le_add_left hij s) (x j) = x i) :
    ∃ a : A, ∀ k, algebraMap A (CongruenceRing D.uniformizer (s+k)) a = x k := by
  let I : Ideal A := Ideal.span {D.uniformizer}
  letI : IsAdicComplete I A := by
    dsimp [I]
    rw [← D.uniformizer_irreducible.maximalIdeal_eq]
    infer_instance
  choose a ha using fun k => Ideal.Quotient.mk_surjective (x k)
  have hp {i j : ℕ} (hij : i ≤ j) : D.uniformizer^(s+i) ∣ a i-a j := by
    have h := hx hij
    rw [← ha j,← ha i] at h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h.symm)
  have hc {i j : ℕ} (hij : i ≤ j) :
      a i ≡ a j [SMOD (I^i • ⊤ : Submodule A A)] := by
    apply SModEq.sub_mem.mpr
    have h := (pow_dvd_pow D.uniformizer (Nat.le_add_left i s)).trans (hp hij)
    simpa only [I,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow] using
      (Ideal.mem_span_singleton.mpr h : a i-a j ∈ Ideal.span {D.uniformizer^i})
  obtain ⟨b,hb⟩ := IsPrecomplete.prec (I:=I) (M:=A) inferInstance (f:=a) hc
  refine ⟨b,fun k => ?_⟩
  -- Use sequence index s+k,not k,to recover the full shifted congruence level.
  have hk : k ≤ s+k := Nat.le_add_left k s
  have h1 := hp hk
  have h2 : D.uniformizer^(s+k) ∣ a (s+k)-b := by
    have h := SModEq.sub_mem.mp (hb (s+k))
    simpa only [I,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using h
  have hz : D.uniformizer^(s+k) ∣ a k-b := by
    simpa only [sub_add_sub_cancel] using dvd_add h1 h2
  have he := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hz)
  change Ideal.Quotient.mk (Ideal.span {D.uniformizer^(s+k)}) b = x k
  exact he.symm.trans (ha k)

private theorem choCaptureGramLimit (s : ℕ) (g : ∀ k, CongruenceSolutions D L (s+k))
    (hg : ∀ {i j} (hij : i ≤ j),
      choCaptureGramProjection L D (s+j) (s+i) (Nat.add_le_add_left hij s) (g j) = g i) :
    ∃ a : Matrix (Fin n) (Fin n) A, a.transpose*L.gram*a=L.gram ∧
      ∀ k, a.map (algebraMap A (CongruenceRing D.uniformizer (s+k))) = (g k).val := by
  have he (i j : Fin n) := choCaptureScalarLimit D s (fun k => (g k).val i j)
    (fun h => congrArg (fun z : CongruenceSolutions D L _ => z.val i j) (hg h))
  choose a0 ha using he
  let a : Matrix (Fin n) (Fin n) A := a0
  have hm (k : ℕ) : a.map (algebraMap A (CongruenceRing D.uniformizer (s+k))) = (g k).val := by
    ext i j
    exact ha i j k
  refine ⟨a,?_,hm⟩
  ext i j
  apply (IsHausdorff.eq_iff_smodEq (I:=IsLocalRing.maximalIdeal A)).mpr
  intro k
  apply SModEq.sub_mem.mpr
  have hmap : (a.transpose*L.gram*a).map
      (algebraMap A (CongruenceRing D.uniformizer (s+k))) =
        L.gram.map (algebraMap A (CongruenceRing D.uniformizer (s+k))) := by
    simp only [Matrix.map_mul,Matrix.transpose_map,hm k]
    exact (g k).property
  have hd : D.uniformizer^(s+k) ∣ (a.transpose*L.gram*a) i j-L.gram i j :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg (fun M => M i j) hmap))
  have hd' := (pow_dvd_pow D.uniformizer (Nat.le_add_left k s)).trans hd
  simpa only [D.uniformizer_irreducible.maximalIdeal_eq,Ideal.smul_eq_mul,
    Ideal.mul_top,Ideal.span_singleton_pow] using
    (Ideal.mem_span_singleton.mpr hd' :
      (a.transpose*L.gram*a) i j-L.gram i j ∈ Ideal.span {D.uniformizer^k})

/-- At every fixed level,all sufficiently deep Gram solutions are
reductions of integral formal units. Depth and units are proved internally. -/
theorem integralUnit_fixedLevel_capture (s : ℕ) :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ hs : s ≤ r,
      ∀ g : CongruenceSolutions D L r,
        ∃ u : L.stableTensorUnits D A,
          (L.unitMonoidMatrix D A u.val).map
            (algebraMap A (CongruenceRing D.uniformizer s)) =
          g.val.map (Ideal.Quotient.factorₐ A
            (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow D.uniformizer hs))) := by
  have hempty : ∃ k, IsEmpty (choCaptureBad L D s k) := by
    by_contra h
    have hn : ∀ k, Nonempty (choCaptureBad L D s k) := by
      intro k
      by_contra hn
      exact h ⟨k,not_nonempty_iff.mp hn⟩
    obtain ⟨g,hg⟩ := choCaptureBad_chain L D s hn
    obtain ⟨a,ha,hm⟩ := choCaptureGramLimit L D s (fun k => (g k).val)
      (fun h => congrArg Subtype.val (hg h))
    apply (g 0).property
    refine ⟨L.integralCaptureUnit D a ha,?_⟩
    change (L.unitMonoidMatrix D A (L.integralCaptureUnit D a ha).val).map
      (algebraMap A (CongruenceRing D.uniformizer s)) =
        (choCaptureGramProjection L D s s le_rfl ((g 0).val)).val
    rw [L.integralCaptureUnit_matrix D a ha]
    exact (hm 0).trans
      (congrArg Subtype.val (choCaptureGramProjection_self L D s ((g 0).val))).symm
  obtain ⟨k,hk⟩ := hempty
  apply Filter.eventually_atTop.mpr
  refine ⟨s+k,fun r hr => ⟨(Nat.le_add_right s k).trans hr,fun g => ?_⟩⟩
  have hh : (choCaptureGramProjection L D r s ((Nat.le_add_right s k).trans hr) g).val ∈
      choCaptureIntegralImage L D s := by
    by_contra h
    let z : choCaptureBad L D s k :=
      ⟨choCaptureGramProjection L D r (s+k) hr g,by
        intro he
        have hc := congrArg Subtype.val (choCaptureGramProjection_comp L D r (s+k) s hr
          (Nat.le_add_right s k) g)
        rw [hc] at he
        exact h he⟩
    exact hk.false z
  exact hh
end LocalDensityMass.BasedLattice
