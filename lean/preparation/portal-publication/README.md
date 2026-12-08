# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common length of two directed cycles with exactly four attachment vertices

## Original statement

    In Question 1.10 take $p=2$ and $s=4$. For a fixed finite difference distance magic oriented base $G$ with a given difference distance magic labeling $g$, call $L\ge 3$ feasible if two vertex-disjoint directed $L$-cycles form an ornament on $(G,g)$ with exactly four attachment vertices. Prove that on every such labeled base of order $n\ge 4$, length $8$ is feasible and every feasible length is at least $8$. Show that for $n<4$ there is no feasible length.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Section 1.2, Question 1.10 at p = 2 and s = 4.

## Definitions and assumptions

    The base is a finite simple oriented graph and $g$ bijectively labels its vertices by $1,\ldots,n$ with a common vertex weight. Edgeless bases and isolated vertices are allowed. The two cycles are disjoint from the base and their vertices are labeled bijectively by $n+1,\ldots,n+2L$. Use the unshifted weighted sum of Definitions 1.4–1.5. The weight is the incoming neighbor label sum minus the outgoing neighbor label sum, so the internal weight on a directed cycle is its predecessor label minus its successor label. Every nonzero absolute internal weight must be a base label. Weight $+a$ for $a>0$ gives an arc from the cycle vertex to the base vertex labeled $a$. Weight $-a$ gives the reverse arc. Internal weight zero gives no joining arc. The sum keeps both sets of internal arcs and both labelings. The resulting oriented graph must have a difference distance magic combined labeling, and exactly four distinct base vertices must be incident to the joining arcs.
