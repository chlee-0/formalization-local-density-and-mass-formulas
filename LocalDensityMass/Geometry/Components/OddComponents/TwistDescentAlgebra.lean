import LocalDensityMass.Geometry.Components.OddComponents.TwistInvolutionPoint

/-! Group identities for the descent in `lem:auxiliary-plane-twist`.

For the same involution point R and its
base change R_T over an A-algebra T with an A-algebra endomorphism sigma of T:
* residue step: g⁻¹ sigma(g) = R_T gives sigma(sigma(g)) = g * R_T * R_T = g, because R_T^2 = 1;
* the map a ↦ sigma(a) R_T is a descent datum when sigma ∘ sigma = id
  ("since sigma(R) = R and R^2 = I");
* a Lang solution g⁻¹ sigma(g) = R_T is a point of the twisted scheme: sigma(g) R_T = g;
* if sigma(a) R_T = a and sigma(P) = R_T P, then sigma(aP) = aP.
These identities hold over every A-algebra T as above. -/
noncomputable section

namespace LocalDensityMass

/-- Abstract residue step: if Phi fixes R and g⁻¹ Phi(g) = R, then Phi(Phi g) = g R R. -/
theorem twistLang_sq_of_fixed {G : Type*} [Group G] (Φ : G →* G) (R g : G)
    (hR : Φ R = R) (hg : g⁻¹ * Φ g = R) : Φ (Φ g) = g * R * R := by
  have h1 : Φ g = g * R := by rw [← hg, mul_inv_cancel_left]
  rw [h1, map_mul, h1, hR]

end LocalDensityMass

namespace LocalDensityMass.BasedLattice
open Matrix
universe u v
variable {A F : Type u} {κ : Type v} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ)
variable {T : Type*} [CommRing T] [Algebra A T] (σ : T →ₐ[A] T)

/-- Residue step at the point group: g⁻¹ sigma(g) = R_T forces sigma(sigma(g)) = g. -/
theorem twistInvolution_lang_sq
    (g : NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram T)
    (hg : g⁻¹ * NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ g =
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (Algebra.ofId A T)
        (twistInvolutionNaivePoint D L t)) :
    NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ
        (NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ g) = g := by
  rw [twistLang_sq_of_fixed (NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ)
      _ g (twistInvolutionNaivePoint_map_sigma D L t σ) hg,
    mul_assoc, twistInvolutionNaivePoint_map_mul_self, mul_one]

/-- a ↦ sigma(a) R_T is a descent datum: applying it twice is the identity when
sigma ∘ sigma = id, using sigma(R_T) = R_T and R_T^2 = 1. -/
theorem twistDescent_datum (hσ : ∀ x, σ (σ x) = x)
    (a : NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram T) :
    NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ
        (NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ a *
          NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (Algebra.ofId A T)
            (twistInvolutionNaivePoint D L t)) *
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (Algebra.ofId A T)
        (twistInvolutionNaivePoint D L t) = a := by
  rw [map_mul, twistInvolutionNaivePoint_map_sigma, mul_assoc,
    twistInvolutionNaivePoint_map_mul_self, mul_one]
  apply NaiveOrthogonal.Point.matrix_injective
  ext i j
  change σ (σ (a.matrix i j)) = a.matrix i j
  exact hσ _

/-- A Lang solution g⁻¹ sigma(g) = R_T is a point of the twisted descent: sigma(g) R_T = g. -/
theorem twistDescent_point_of_lang
    (g : NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram T)
    (hg : g⁻¹ * NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ g =
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (Algebra.ofId A T)
        (twistInvolutionNaivePoint D L t)) :
    NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ g *
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (Algebra.ofId A T)
        (twistInvolutionNaivePoint D L t) = g := by
  have h1 : NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ g =
      g * NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (Algebra.ofId A T)
        (twistInvolutionNaivePoint D L t) := by
    rw [← hg, mul_inv_cancel_left]
  rw [h1, mul_assoc, twistInvolutionNaivePoint_map_mul_self, mul_one]

/-- Source: sigma(aP) = sigma(a) R P = aP. If sigma(a) R_T = a and sigma(P) = R_T P, the
matrix aP is sigma-invariant. With T the root-adjoined ring, `twistMatrixP_sigma` supplies
sigma(P) = R P for the same R (`twistInvolutionNaivePoint_matrix`). -/
theorem twistDescent_matrix_invariant
    (a : NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram T)
    (P : Matrix (Fin (n+2*k)) (Fin (n+2*k)) T)
    (ha : NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram σ a *
      NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram (Algebra.ofId A T)
        (twistInvolutionNaivePoint D L t) = a)
    (hP : P.map σ = (NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram
      (Algebra.ofId A T) (twistInvolutionNaivePoint D L t)).matrix * P) :
    (a.matrix * P).map σ = a.matrix * P := by
  have ha' : a.matrix.map σ * (NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram
      (Algebra.ofId A T) (twistInvolutionNaivePoint D L t)).matrix = a.matrix :=
    congrArg (fun p => p.matrix) ha
  calc (a.matrix * P).map σ = a.matrix.map σ * P.map σ :=
        Matrix.map_mul (f := σ.toRingHom)
    _ = a.matrix.map σ * ((NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram
          (Algebra.ofId A T) (twistInvolutionNaivePoint D L t)).matrix * P) := by rw [hP]
    _ = (a.matrix.map σ * (NaiveOrthogonal.Point.mapHom (multiHyperbolicSum D L t).gram
          (Algebra.ofId A T) (twistInvolutionNaivePoint D L t)).matrix) * P := by
        rw [Matrix.mul_assoc]
    _ = a.matrix * P := by rw [ha']

end LocalDensityMass.BasedLattice
