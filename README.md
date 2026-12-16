# Bounding unsuitable candidates in the oriented subdivision embedding

## Original statement

At a fixed step of the backward choice in Section 4, let $r$ be the number of arcs leaving the current vertex. Among its $42r+2$ scattered candidates, at most $42r$ fail the stated weighted neighborhood inequalities over subsets of outgoing arc and destination candidate pairs.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Vertex sets are finite, and weights and capacities are real-valued. The ordered tournament, capacity, and candidate conditions are those stated at the cited locator.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 4, Claim 1

We say that $x$ is good if $|F|\leq\frac{L_{i}}{4}\,p_{i}\bigl(\Lambda(x,F)\bigr)\quad\text{for every }F\subseteq Y_{i},$ and bad otherwise. At most $42r_{i}$ vertices of $S_{i}$ are bad.
