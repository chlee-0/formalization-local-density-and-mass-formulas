import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IntegralMuScheme
import LocalDensityMass.Foundations.OrthogonalGroups.CyclicIsometryCoordinates

/-!
# The split odd-prime lift

The residue morphism is prescribed by the image of the primitive root.
In the split case, lift its generator through the complete adic tower
and use the constant cyclic splitting to recover the homomorphism.
The quotient scalar map compares the whole morphisms, and evaluation on
the generator recovers the integral isometry via `eq2c`.

`IntegralCyclicScheme.points` expresses a map into the base-changed
target by its pullback on the terminal algebra. The receiving scalar
algebra is fixed, so these coordinates determine the map over it.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped CategoryTheory.MonObj MonoidalCategory

namespace LocalDensityMass.Manuscript.Section05

universe u
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction

/-- Pull back a terminal coordinate along a polynomial μₗ morphism.
The underlying ring map is obtained using the base-through the receiving ring. -/
def splitMuCoordinates {A O : Type u} [CommRing A] [CommRing O] [Algebra A O]
    (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
    (l : ℕ) [NeZero l]
    (f : PolynomialCyclicSplit.scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O) :
    R →+* PolynomialCyclicSplit.coordinate (O := O) l := by
  let S := PolynomialCyclicSplit.coordinate (O := O) l
  letI : Algebra A S := ((algebraMap O S).comp (algebraMap A O)).toAlgebra
  letI : SMul A S := Algebra.toSMul
  letI : SMul O S := Algebra.toSMul
  letI : Module A S := Algebra.toModule
  letI : Module O S := Algebra.toModule
  letI : IsScalarTower A O S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (coordinates (A := A) R (IntegralCyclicScheme.points (A := A) R O S f)).toRingHom

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local instance splitMuTerminalGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group

local instance splitMuReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm

/-- The split odd-prime case of the homomorphism lift in Conrad's Corollary B.3.5.
The residue morphism is determined by the image of the descended
kernel point. The equality compares ring maps on the entire terminal
coordinate algebra, and evaluation gives an exact-order integral isometry. -/
theorem residualReducedKernelPoint_splitMuPrimeLift
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) (hx : orderOf x = l) :
    letI : NeZero l := ⟨hl.ne_zero⟩
    let R := (L.geometricDilatationStage D m).carrier
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra κ E,
      letI := hE
      letI := hF
      letI := hA
      letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
      ∃ j : E →ₐ[κ] K, Function.Injective j ∧
        ∃ q : affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm,
          affineMap j ≫ q = x ∧ orderOf q = l ∧
          ∃ z : E, orderOf z = l ∧
            ∃ p : Polynomial A, p.Monic ∧
              ∃ hf : Module.Finite A (AdjoinRoot p), ∃ he : Algebra.Etale A (AdjoinRoot p),
                ∃ hr : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
                  letI := hf
                  letI := he
                  letI := hr
                  letI := hd
                  let O := AdjoinRoot p
                  IsDiscreteValuationRing O ∧ IsAdicComplete (maximalIdeal O) O ∧
                    ∃ ρ : O →ₐ[A] E, Function.Surjective ρ ∧
                      RingHom.ker ρ.toRingHom = maximalIdeal O ∧
                      (maximalIdeal A).map (algebraMap A O) = maximalIdeal O ∧
                      Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal O) = 1 ∧
                      IsUnit (l : O) ∧
                      ∃ a : O, ∃ ha : a ^ l = 1, ρ a = z ∧ orderOf a = l ∧
                        ∃ hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)),
                          let q₀ := L.reducedKernelIntegralModelPoint D m hm E q
                          ∃ hq₀ : orderOf q₀ = l,
                            let ha₀ : (ρ a) ^ l = 1 := by rw [← map_pow, ha, map_one]
                            let hu₀ : ∀ i j : Fin l, i ≠ j →
                                IsUnit ((ρ a) ^ (i : ℕ) - (ρ a) ^ (j : ℕ)) :=
                              fun i j hij => by simpa only [map_sub, map_pow] using (hu i j hij).map ρ
                            let f₀ := IntegralMuScheme.morphism R E l (ρ a) ha₀ hu₀ q₀ hq₀
                            letI := PolynomialCyclicSplit.schemeGroup l (ρ a) ha₀ hu₀
                            letI := IntegralCyclicScheme.targetGroup (A := A) R E
                            let zPoint := IntegralMuScheme.labelledPoint E l (ρ a) ha₀ hu₀
                              (Multiplicative.ofAdd (1 : ZMod l))
                            IsMonHom f₀ ∧
                              coordinates (PolynomialCyclicSplit.coordinate (O := E) l) zPoint
                                (AdjoinRoot.root (PolynomialCyclicSplit.polynomial (O := E) l)) = z ∧
                              (IntegralCyclicScheme.points (A := A) R E E) (zPoint ≫ f₀) = q₀ ∧
                              ∃ f : PolynomialCyclicSplit.scheme (O := O) l ⟶
                                  IntegralCyclicScheme.target (A := A) R O,
                                letI := PolynomialCyclicSplit.schemeGroup l a ha hu
                                letI := IntegralCyclicScheme.targetGroup (A := A) R O
                                IsMonHom f ∧
                                  (PolynomialCyclicSplit.scalarMap l ρ.toRingHom).comp
                                      (splitMuCoordinates (A := A) (O := O) R l f) =
                                    splitMuCoordinates (A := A) (O := E) R l f₀ ∧
                                  let aPoint := IntegralMuScheme.labelledPoint O l a ha hu
                                    (Multiplicative.ofAdd (1 : ZMod l))
                                  let g := (IntegralCyclicScheme.points (A := A) R O O) (aPoint ≫ f)
                                  coordinates (PolynomialCyclicSplit.coordinate (O := O) l) aPoint
                                      (AdjoinRoot.root (PolynomialCyclicSplit.polynomial (O := O) l)) = a ∧
                                    orderOf g = l ∧ pointsMap R ρ g = q₀ ∧
                                    orderOf (L.smoothTensorPoints D m O g) = l := by
  letI : NeZero l := ⟨hl.ne_zero⟩
  let R := (L.geometricDilatationStage D m).carrier
  obtain ⟨E, hE, hF, hA, hfield⟩ :=
    L.residualReducedKernelPoint_integral_root_field D m hm K x l hl hne
  letI := hE
  letI := hF
  letI := hA
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨j, hj, q, z, hz, hqx, hqord, _, _, _, p, hp, hf, he, hr, hd, hdvr,
    hcomplete, ρ, hρ, hker, hmax, hram, hunit, hroot⟩ := hfield
  letI := hf
  letI := he
  letI := hr
  letI := hd
  let O := AdjoinRoot p
  obtain ⟨a, ⟨ha, haz, haord, _, hu⟩, _⟩ := hroot
  have hqord' : orderOf q = l := hqord.trans hx
  let q₀ := L.reducedKernelIntegralModelPoint D m hm E q
  have hq₀ : orderOf q₀ = l :=
    (L.reducedKernelIntegralModelPoint_order D m hm E q).trans hqord'
  let ha₀ : (ρ a) ^ l = 1 := by rw [← map_pow, ha, map_one]
  let hu₀ : ∀ i j : Fin l, i ≠ j → IsUnit ((ρ a) ^ (i : ℕ) - (ρ a) ^ (j : ℕ)) :=
    fun i j hij => by simpa only [map_sub, map_pow] using (hu i j hij).map ρ
  let f₀ := IntegralMuScheme.morphism R E l (ρ a) ha₀ hu₀ q₀ hq₀
  obtain ⟨g, hg, _, hgord⟩ :=
    L.complete_prime_order_lift D m hm O ρ hρ hker l hl hne q₀ hq₀
  let f := IntegralMuScheme.morphism R O l a ha hu g hgord
  have hredord : orderOf (pointsMap R ρ g) = l := by rw [hg, hq₀]
  have hf₀ (y : affine (A := A) E ⟶ affine (A := A) R) (hy : orderOf y = l)
      (heq : y = q₀) :
      IntegralMuScheme.morphism R E l (ρ a) ha₀ hu₀ y hy = f₀ := by
    subst y
    rfl
  have hfscalar :
      (PolynomialCyclicSplit.scalarMap l ρ.toRingHom).comp
          (splitMuCoordinates (A := A) (O := O) R l f) =
        splitMuCoordinates (A := A) (O := E) R l f₀ := by
    rw [← hf₀ (pointsMap R ρ g) hredord hg]
    apply RingHom.ext
    intro r
    exact IntegralMuScheme.morphism_coordinates_scalar R O l a ha hu g hgord ρ hredord r
  refine ⟨E, hE, hF, hA, j, hj, q, hqx, hqord', z, hz, p, hp, hf, he, hr, hd, hdvr,
    hcomplete, ρ, hρ, hker, hmax, hram, hunit, a, ha, haz, haord, hu, hq₀, ?_, ?_, ?_,
    f, ?_, hfscalar, ?_, ?_⟩
  · exact IntegralMuScheme.morphism_isMonHom R E l (ρ a) ha₀ hu₀ q₀ hq₀
  · exact (IntegralMuScheme.labelledPoint_generator_root E l (ρ a) ha₀ hu₀).trans haz
  · exact IntegralMuScheme.morphism_generator R E l (ρ a) ha₀ hu₀ q₀ hq₀
  · exact IntegralMuScheme.morphism_isMonHom R O l a ha hu g hgord
  · exact IntegralMuScheme.labelledPoint_generator_root O l a ha hu
  · let evaluated := (IntegralCyclicScheme.points (A := A) R O O)
      (IntegralMuScheme.labelledPoint O l a ha hu
        (Multiplicative.ofAdd (1 : ZMod l)) ≫ f)
    change orderOf evaluated = l ∧ pointsMap R ρ evaluated = q₀ ∧
      orderOf (L.smoothTensorPoints D m O evaluated) = l
    have heval : evaluated = g :=
      IntegralMuScheme.morphism_generator R O l a ha hu g hgord
    rw [heval]
    exact ⟨hgord, hg, (L.smoothTensorPoints_order D m O g).trans hgord⟩

end LocalDensityMass.Manuscript.Section05
