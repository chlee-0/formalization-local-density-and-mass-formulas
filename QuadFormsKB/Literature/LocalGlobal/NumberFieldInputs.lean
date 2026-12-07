import QuadFormsKB.Defs.NumberField

/-!
# Hypotheses for the Hasse–Minkowski theorem over number fields

Serre’s proof uses quadratic Hilbert reciprocity, the local–global theorem for
squares, the existence of elements with prescribed Hilbert symbols, the Hasse
norm theorem for quadratic extensions, and multiplicativity of the Hilbert
symbol at finite places. Lam’s proof uses the local–global theorem for squares
and the Hasse norm theorem for quadratic extensions.
-/

open NumberField

namespace QuadFormsKB.NFInputs

variable {F : Type} [Field F] [NumberField F]

/-! The local–global results below use the stated input hypotheses. -/

/-- **The two inputs of Lam's proof, for every number field.** Lam's proof of Hasse–Minkowski
(Ch. VI, Thm. 3.1) needs only the binary and ternary cases, i.e. These two statements, but for
**all** number fields (the $n = 4$ step passes to a quadratic extension $L = F(\sqrt d)$):

- `isSquare_iff_everywhere`: `isSquare_iff_everywhere_nf` for every number field $L$;
- `hasse_norm`: `hilbert_eq_one_of_everywhere_nf` for every number field $L$.

Reciprocity, prescribed symbols and multiplicativity of the local symbol are **not** needed on this
argument (compare `HMInputs`). -/
structure LamInputs : Prop where
  isSquare_iff_everywhere : ∀ (L : Type) [Field L] [NumberField L] (a : L),
    IsSquare a ↔ NFPlace.Everywhere (F := L) fun K _ _ => IsSquare (algebraMap L K a)
  hasse_norm : ∀ (L : Type) [Field L] [NumberField L] (a b : L), a ≠ 0 → b ≠ 0 →
    (∀ v : NFPlace L, v.hilbert a b = 1) → hilbertSymbol L a b = 1

end QuadFormsKB.NFInputs
