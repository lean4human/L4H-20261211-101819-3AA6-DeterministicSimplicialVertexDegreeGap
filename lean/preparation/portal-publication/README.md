# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gap between the two largest distinct vertex degrees in deterministic simplicial complexes

## Original statement

    For every integer generation $n\ge 2$, let $M(n)$ and $\widetilde M(n)$ be the largest and second-largest elements of the set of distinct vertex degrees in the generation-$n$ complex. With $m=n-2$, prove the conjectured identity
    $$
    M(n)-\widetilde M(n) = \left.\frac{d^{m}}{dx^{m}}\!\left(\frac{e^x}{1-x}\right)\right|_{x=0}
    = m!\sum_{j=0}^{m}\frac{1}{j!}
    = \sum_{j=0}^{m}\binom{m}{j}(m-j)!.
    $$
    The finite sum on the right is the natural-number form of the derivative in the paper. Multiplying the series for $e^x$ and $1/(1-x)$ gives the coefficient of $x^m$ as $\sum_{j=0}^{m}1/j!$, and the derivative of order $m$ at zero multiplies that coefficient by $m!$.

## Source or original work

    S. N. Dorogovtsev and P. L. Krapivsky. Deterministic simplicial complexes. First arXiv version, 2025. Section Two, subsection C, Upper degrees, page five, equation forty-three and the sentence immediately following it.

## Definitions and assumptions

    Use the unconstrained deterministic growth model. Generation zero consists of a single vertex. At each step, retain all the existing nonempty simplices. Assign a separate fresh vertex to each existing nonempty simplex, and add every face formed by adjoining that new vertex to a subset of its parent simplex, including the empty subset. The degree of a vertex is the number of edges containing it. The first two generations have a single distinct degree each. From generation two onward, a vertex just attached to a singleton has degree one, while the initial vertex gains at least one neighbor per step.
