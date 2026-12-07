import LocalDensityMass.Geometry.WallForm.WallBlockRanks

/-! The Wall form on the image of I-g, over the base ring.
Only the second variable is descended. No saturation or inverse of two occurs. -/
noncomputable section
namespace LocalDensityMass.WallForm
universe u v
variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

/-- The moved map. -/
def moved (g : V ≃ₗ[R] V) : V →ₗ[R] V := LinearMap.id-g.toLinearMap

/-- The image module, also over integral coefficient rings. -/
abbrev Space (g : V ≃ₗ[R] V) := LinearMap.range (moved g)

/-- Image point with its preimage. -/
def image (g : V ≃ₗ[R] V) (x : V) : Space g := (moved g).rangeRestrict x

/-- The full adjoint identity from the isometry. -/
theorem adjoint (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (x y : V) : h (g x) y=h x (g.symm y) := by
  simpa only [g.apply_symm_apply] using hg x (g.symm y)

/-- The pairing annihilates every ambiguity in the second preimage. -/
theorem annihilates (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (v : Space g) (z : V)
    (hz : moved g z=0) : h v.val z=0 := by
  rcases v.property with ⟨x,hx⟩
  have hfix : g z=z := (sub_eq_zero.mp hz).symm
  have hinv : g.symm z=z := by apply g.injective; simp only [g.apply_symm_apply,hfix]
  rw [← hx]
  change h (x-g x) z=0
  rw [map_sub, LinearMap.sub_apply, adjoint h g hg, hinv, sub_self]

/-- The full second-preimage pairing as a linear map into the image dual. -/
def preimagePairing (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V) :
    V →ₗ[R] Space g →ₗ[R] R := (LinearMap.comp h (LinearMap.range (moved g)).subtype).flip

/-- Every kernel vector is killed by the entire preimage pairing. -/
theorem kernel_le (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) :
    LinearMap.ker (moved g) ≤ LinearMap.ker (preimagePairing h g) := by
  intro z hz
  apply LinearMap.ext
  intro v
  exact annihilates h g hg v z hz

/-- The source χ on the same image module, descended from its entire defining pairing. -/
def form (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) : LinearMap.BilinForm R (Space g) :=
  (((LinearMap.ker (moved g)).liftQ (preimagePairing h g) (kernel_le h g hg)).comp
    (moved g).quotKerEquivRange.symm.toLinearMap).flip

/-- The defining source eq3a holds for every moved vector and every preimage. -/
theorem apply_image (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (v : Space g) (y : V) :
    form h g hg v (image g y)=h v.val y := by
  change (LinearMap.ker (moved g)).liftQ (preimagePairing h g) (kernel_le h g hg)
    ((moved g).quotKerEquivRange.symm (image g y)) v=h v.val y
  have he : (moved g).quotKerEquivRange.symm (image g y) =
      (LinearMap.ker (moved g)).mkQ y :=
    LinearMap.quotKerEquivRange_symm_apply_image (moved g) y ⟨y, rfl⟩
  rw [he]
  rfl

/-- Whole bilinear uniqueness. No chosen section changes the Wall form. -/
theorem unique (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (b : LinearMap.BilinForm R (Space g))
    (hb : ∀ v y, b v (image g y)=h v.val y) : b=form h g hg := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  rcases w.property with ⟨y,hy⟩
  have hw : w=image g y := Subtype.ext hy.symm
  rw [hw, hb, apply_image]

/-- Source eq3b, including nonsymmetric χ and the symmetric h. -/
theorem symmetric_sum (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (hh : h.IsSymm) (v w : Space g) :
    form h g hg v w+form h g hg w v=h v.val w.val := by
  rcases v.property with ⟨x,hx⟩
  rcases w.property with ⟨y,hy⟩
  have hv : v=image g x := Subtype.ext hx.symm
  have hw : w=image g y := Subtype.ext hy.symm
  rw [hv,hw,apply_image,apply_image]
  change h (x-g x) y+h (y-g y) x=h (x-g x) (y-g y)
  simp only [map_sub, LinearMap.sub_apply, hg, hh.eq y x, hh.eq (g y) x]
  abel

/-- Source diagonal identity retains multiplication by two in the base ring. -/
theorem diagonal (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (hh : h.IsSymm) (v : Space g) :
    2*form h g hg v v=h v.val v.val := by
  simpa only [two_mul] using symmetric_sum h g hg hh v v

/-- Left separation follows from the full form, not its restriction to the image. -/
theorem separatingLeft (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (hn : h.Nondegenerate) :
    (form h g hg).SeparatingLeft := by
  intro v hv
  apply Subtype.ext
  exact hn.1 v.val (fun y => by rw [← apply_image h g hg]; exact hv _)

/-- Right separation also uses the automorphism and the entire form. -/
theorem separatingRight (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (hn : h.Nondegenerate) :
    (form h g hg).SeparatingRight := by
  intro w hw
  rcases w.property with ⟨y,hy⟩
  have hw' : w=image g y := Subtype.ext hy.symm
  have hz : y-g.symm y=0 := hn.2 _ (fun x => by
    have he := hw (image g x)
    rw [hw', apply_image] at he
    change h (x-g x) y=0 at he
    simpa only [map_sub, LinearMap.sub_apply, adjoint h g hg] using he)
  have hfix : g y=y := by
    have he := congrArg g (sub_eq_zero.mp hz)
    simpa only [g.apply_symm_apply] using he
  apply Subtype.ext
  rw [← hy]
  exact sub_eq_zero.mpr hfix.symm

/-- Two-sided nondegeneracy over the same ring/module. -/
theorem nondegenerate (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (hn : h.Nondegenerate) :
    (form h g hg).Nondegenerate :=
  ⟨separatingLeft h g hg hn, separatingRight h g hg hn⟩

/-- Entire source uniqueness characterization of the moved vector. -/
theorem characterizes_image (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (hn : h.Nondegenerate) (w : Space g) (x : V) :
    (∀ v, form h g hg v w=h v.val x) ↔ w=image g x := by
  constructor
  · intro hw
    apply sub_eq_zero.mp
    exact (nondegenerate h g hg hn).2 _ (fun v => by
      rw [map_sub, hw, apply_image, sub_self])
  · rintro rfl
    exact fun v => apply_image h g hg v x

/-- χ(v,M) ideal, using every image-lattice point. -/
def imageIdeal (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (v : Space g) : Ideal R :=
  Ideal.span (Set.range (fun w : Space g => form h g hg v w))

/-- H(v,L) ideal, using every lattice coordinate. -/
def pairingIdeal (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V) (v : Space g) : Ideal R :=
  Ideal.span (Set.range (fun y : V => h v.val y))

/-- Source eq3c is exact equality of the entire value sets before taking ideals. -/
theorem value_range (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (v : Space g) :
    Set.range (fun w : Space g => form h g hg v w)=Set.range (fun y : V => h v.val y) := by
  ext a
  constructor
  · rintro ⟨w,rfl⟩
    rcases w.property with ⟨y,hy⟩
    refine ⟨y, ?_⟩
    change h v.val y=form h g hg v w
    rw [show w=image g y from Subtype.ext hy.symm, apply_image]
  · rintro ⟨y,rfl⟩
    exact ⟨image g y,apply_image h g hg v y⟩

/-- Exact ideal eq3c on the image lattice, without saturating it. -/
theorem ideal_eq (h : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, h (g x) (g y)=h x y) (v : Space g) :
    imageIdeal h g hg v=pairingIdeal h g v := by
  unfold imageIdeal pairingIdeal
  rw [value_range]
end LocalDensityMass.WallForm
