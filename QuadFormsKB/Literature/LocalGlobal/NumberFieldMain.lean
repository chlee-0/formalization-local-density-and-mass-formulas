import QuadFormsKB.Literature.LocalGlobal.HasseMinkowskiNFMain
import QuadFormsKB.Literature.HasseNorm.Reciprocity
import QuadFormsKB.Witt.Represents

/-!
# Local–global theorems for quadratic forms over number fields

The local–global theorem for representation follows from Hasse–Minkowski by
adjoining a line of norm −a to test representation of a nonzero scalar a.
Quadratic Hilbert reciprocity, the local–global criterion for squares, the Hasse
norm theorem for quadratic extensions, multiplicativity of the Hilbert symbol
at finite places, and the existence of global elements with prescribed local
Hilbert symbols supply the hypotheses of Serre’s proof of Hasse–Minkowski.
-/

open NumberField

namespace QuadFormsKB

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- **Hilbert reciprocity over a number field $F$:** for $a, b \in F^\times$, the local symbol
$(a,b)_v$ is $-1$ at only finitely many places $v$, and at an even number of them
(equivalently $\prod_v (a,b)_v = 1$). Proved as `HN.hilbert_product_formula_nf`
(`HasseNorm/Reciprocity.lean` : Weil index + adelic Poisson summation), same
statement. -/
@[kb "omeara1963" "§71D, 71:18, p. 201 (Hilbert's reciprocity law)"]
theorem hilbert_reciprocity_nf (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    {v : NFPlace F | v.hilbert a b = -1}.Finite ∧
      Even {v : NFPlace F | v.hilbert a b = -1}.ncard :=
  HN.hilbert_product_formula_nf a b ha hb

/-- **Local–global representation over a number field $F$:** a nondegenerate form over $F$
represents $c \in F^\times$ over $F$ iff it represents $c$ over every completion $F_v$.

*Proof* (O'Meara 66:3; Serre IV §3.2, Cor. 1). Over any field $K \supseteq F$, $Q$ represents $c \ne 0$
iff $Q \perp \langle -c \rangle$ is isotropic (`QuadForm.representsIn_iff_isotropicIn_orthSum`); apply
`hasseMinkowski_nf` to the nondegenerate form $Q \perp \langle -c \rangle$. -/
@[kb "omeara1963" "§66, 66:3, p. 189; cassels1978 Ch. 6, Cor. 2 to Thm. 1.1, p. 76"]
theorem represents_iff_everywhere_nf (Q : QuadForm F n) (hQ : Q.Nondegenerate) (c : F)
    (hc : c ≠ 0) :
    Q.RepresentsIn F c ↔ NFPlace.Everywhere (F := F) fun K _ _ => Q.RepresentsIn K c := by
  have hc' : ∀ i, (![-c] : Fin 1 → F) i ≠ 0 := fun i => by
    simpa [Subsingleton.elim i 0] using hc
  rw [QuadForm.representsIn_iff_isotropicIn_orthSum F hQ c,
    hasseMinkowski_nf _ (QuadForm.nondegenerate_orthSum hQ (QuadForm.nondegenerate_diag hc'))]
  refine forall_congr' fun v => ?_
  cases v with
  | infinite w => exact (QuadForm.representsIn_iff_isotropicIn_orthSum w.Completion hQ c).symm
  | finite v =>
    exact (QuadForm.representsIn_iff_isotropicIn_orthSum (v.adicCompletion F) hQ c).symm

namespace NFInputs

end NFInputs

end QuadFormsKB
