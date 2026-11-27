# Brooks' theorem, in Lean 4

A machine-checked proof of **Brooks' theorem** (1941), one of the classical results of graph
colouring:

> If every vertex of a finite graph has at most k neighbours, k ≥ 3, and the graph has no
> k + 1 vertices that are all adjacent to each other, then the graph can be coloured with k colours.

Equivalently, χ(G) ≤ Δ(G) whenever Δ(G) ≥ 3 and G contains no K_{Δ+1}. Greedy colouring always
gives Δ + 1 colours. Brooks' theorem says that complete graphs (and, for Δ = 2, odd cycles) are
the only graphs that need that many.

## Lean

```lean
theorem Brooks.colorable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) (hk : 3 ≤ k)
    (hfree : G.CliqueFree (k + 1)) : G.Colorable k

theorem Brooks.chromaticNumber_le_maxDegree ... (h3 : 3 ≤ G.maxDegree)
    (hfree : G.CliqueFree (G.maxDegree + 1)) : G.chromaticNumber ≤ G.maxDegree
```

- `BrooksLean/Basic.lean`: the whole proof, about 600 lines, on top of Mathlib. It uses only the
  standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- The proof follows **Zając's short proof** (2018), which avoids connectivity arguments:
  strong induction on the vertex set, a maximal path through two non-adjacent neighbours, and
  greedy colouring along paths and cycles. The module docstring has a step-by-step outline.

```bash
lake exe cache get
lake build
```

## References

- R. L. Brooks, *On colouring the nodes of a network*, Proc. Cambridge Philos. Soc. 37 (1941),
  194–197.
- M. Zając, *A short proof of Brooks' theorem*,
  [arXiv:1805.11176](https://arxiv.org/abs/1805.11176).
