# Local density formulas for quadratic lattices and the Smith–Minkowski–Siegel mass formula

A Lean 4 formalization of the main results of
[*A uniform closed formula for local densities of dyadic quadratic lattices*](https://arxiv.org/abs/2612.10202)
by Sungmun Cho, Chul-hee Lee, and Jungin Lee (arXiv:2612.10202). It also
formalizes the orthogonal case of Gan–Yu's local density formula in the
non-dyadic case (Theorem 7.3) and of the Smith–Minkowski–Siegel mass formula
(Theorem 10.20) for totally positive definite lattices of rank at least 3
over totally real number fields. The formalization of the mass formula is
adapted from Jonathan Hanke's quadratic forms library; the slice it uses is
included as QuadFormsKB (Apache-2.0, see [QuadFormsKB/NOTICE](QuadFormsKB/NOTICE)).

## The local density

Let $p$ be a prime and let $K$ be a finite extension of $\mathbb Q_p$,
with ring of integers $\mathcal O$, uniformizer $\pi$, and residue field of size $q$.
Let $G$ be the Gram matrix of an integral symmetric bilinear form on a free
$\mathcal O$-lattice $L$ of rank $n\ge1$, nondegenerate over $K$. Its local density is

```math
\beta_L=\lim_{k\to\infty}\tfrac12\,q^{-k\,n(n-1)/2}\, \left|\{X\in M_n(\mathcal O/\pi^k):X^tGX\equiv G \bmod \pi^k\}\right|.
```

## Closed formulas for dyadic and non-dyadic local densities

A place or local field is dyadic if its residue characteristic is 2 and
non-dyadic otherwise (2 is a unit).
Let $I_{\mathrm{ev}}$ and $I_{\mathrm{odd}}$ index the nonzero residual spaces
$V_i$ of even and odd dimension, respectively. Put $r_i=\lfloor\dim V_i/2\rfloor$
and $P_a(q)=\prod_{j=1}^a(1-q^{-2j})$. For $i\in I_{\mathrm{ev}}$, let
$\varepsilon_i=1$ if $V_i$ is split and $\varepsilon_i=-1$ otherwise. With

```math
R(q)=\prod_{i\in I_{\mathrm{ev}}}(1-\varepsilon_i q^{-r_i})P_{r_i-1}(q) \prod_{i\in I_{\mathrm{odd}}}P_{r_i}(q),
```

the two formulas are

```math
\begin{aligned} \beta_L &= 2^{\beta+\lvert I_{\mathrm{ev}}\rvert-1}\, q^{N}\, R(q) && \text{(dyadic, this paper)},\\ \beta_L &= 2^{\lvert I_{\mathrm{odd}}\rvert+\lvert I_{\mathrm{ev}}\rvert-1}\, q^{N_{\mathrm{odd}}}\, R(q) && \text{(non-dyadic, Gan–Yu 7.3)}. \end{aligned}
```

| | dyadic | non-dyadic |
|---|---|---|
| residual spaces $V_i$ | the residual quadratic spaces of the paper | reductions of rescaled Jordan blocks |
| exponent of 2 | $\beta+\lvert I_{\mathrm{ev}}\rvert-1$, with $\beta=\lvert I_{\mathrm{odd}}\rvert-\sum_{i=0}^{s_t+e-2}\ell_i$ (below) | $\lvert I_{\mathrm{odd}}\rvert+\lvert I_{\mathrm{ev}}\rvert-1$ |
| exponent of $q$ | volume exponent $N$ (below) | $N_{\mathrm{odd}}=\sum_{i\lt j}i\,n_in_j+\sum_i i\,n_i(n_i+1)/2$ |
| sign $\varepsilon_i$ | split sign of $V_i$ | split sign of $V_i$ |
| Lean | `MainResults.localDensity_eq_dyadic` | `MainResults.localDensity_eq_ganYu` |

**Dyadic case (Theorem 1.2).** The formula holds for
positive-rank integral symmetric bilinear lattices over the integers of any
finite extension of $\mathbb Q_2$ with nondegenerate generic form.
`localDensity_eq_dyadic` is its instance at the places of a number field above 2.
The volume exponent is
(`LocalDensityMass.FiniteExtension.physicalN_weighted_gap_minimum`)

```math
N=\sum_{i}\Bigl(i\,\frac{n_i(n_i+1)}{2}+e+(n_i-1)\Bigl(\Bigl\lfloor\frac{\nu_i+\omega_i}{2}\Bigr\rfloor-i\Bigr)\Bigr)+\sum_{i\lt j}i\,n_in_j-\sum_{i\lt s_t}\Bigl(e-\Bigl\lfloor\frac{f_i}{2}\Bigr\rfloor\Bigr)_+
```

where $i,j$ run over the Jordan scales, $s_t$ is the largest scale, $n_i$ the Jordan
ranks, $e$ the ramification index over $\mathbb Q_2$, $\nu_i$ and $\omega_i$ the
exponents of O'Meara's norm and weight ideals of the paper's lattices $A_i$,
and $f_i$ the exponent of the fundamental ideal between consecutive scales.
In $\beta$, $\ell_i=1$ if the norm group $\mathfrak gA_{i+1}$ contains an element of
valuation $e+i$ and $\ell_i=0$ otherwise.

**Non-dyadic case (Gan–Yu 7.3, orthogonal case).** The formula holds for every
Jordan basis; $n_i$ are the Jordan block ranks.

## The Smith–Minkowski–Siegel mass formula

For a totally positive definite integral bilinear lattice $M$ of rank $n\ge3$
over a totally real number field $F$, `MainResults.mass_eq_ganYu` gives

```math
\mathrm{Mass}(M)=\lvert d_F\rvert^{n(n-1)/4}\,\Bigl(\frac{\mu}{\lambda}\Bigr)^{[F:\mathbb{Q}]}\,[M^{\perp}:M]^{(n+1)/2}\,\Bigl(\prod_{v\lt \infty}\beta_{M_v}\Bigr)^{-1}
```

The mass uses full orthogonal groups, $d_F$ is the discriminant of $F$,
$\mu/\lambda=2\prod_{j=1}^{n}\Gamma(j/2)\pi^{-j/2}$ is the archimedean factor, $M^{\perp}$ is the dual for the bilinear form $h$ with $Q(x)=h(x,x)$,
and $\beta_{M_v}$ is `M.localDensity v`.

## Building

[MainResults.lean](MainResults.lean) states the four theorems and prints
their axioms: only `propext`, `Classical.choice` and `Quot.sound`. With Elan
installed, run from the repository root:

```sh
lake exe cache get
lake build
```

## License and citation

[Apache-2.0](LICENSE). For the mathematics, cite the paper
([arXiv:2612.10202](https://arxiv.org/abs/2612.10202)). For the formalization, use
[CITATION.cff](CITATION.cff) ("Cite this repository" on GitHub).

## Related project

The repository
[formalization-of-smith-minkowski-siegel-mass-formula](https://github.com/chlee-0/formalization-of-smith-minkowski-siegel-mass-formula)
formalizes the Smith–Minkowski–Siegel mass formula for positive-definite
integral quadratic forms of all positive ranks, including its application to
the total masses of unimodular lattices. While that project is restricted to
$\mathbb{Z}$, the present work treats totally real number fields and provides
explicit formulas for local densities at both dyadic and non-dyadic places.
