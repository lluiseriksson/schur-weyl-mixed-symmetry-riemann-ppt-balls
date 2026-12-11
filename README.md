# Exact Inscribed PPT Balls in Mixed-Symmetry Schur-Weyl Irreps

Companion 5-layer verification repository for **Discovery Cycle #36**:
*Exact Inscribed PPT Balls in Mixed-Symmetry Schur-Weyl Irreps: The $S_3$ Multiplicity Bloch-Ball Theorem, Universal Quartic-over-Quadratic Reduction, Hook-Irrep Law, Five-Phase Rational Ladder, and Asymptotic Spectral Saturation in the Riemann Curvature Space $\mathcal{D}(V_{(2,2)}(\mathbb{C}^d))$* (Lluis Eriksson, 2026).

## Verification Layers
1. **Layer 1 (`verify_schur_weyl_mixed_ppt.py`):** 16/16 AST-pure exact-$\mathbb{Q}/\mathbb{Z}$ checks (`0 float`, `0 complex`, `0 ast.Div`) emitting `MANIFEST.json`.
2. **Layer 2 (`lean/SchurWeylMixedPPT.lean`):** 38 standalone zero-import constructive Lean 4.36.0 theorems (`-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`).
3. **Layer 3 (`tests/test_adversarial.py`):** 20 independent adversarial `pytest` checks (randomized Bloch-ball, complex-conjugation hook checks, 4D Riemann PPT ball membership, and branch-crossover checks).
4. **Layer 4 (`scripts/generate_figures.py`):** 3× 300-DPI STIX publication figures in `paper/figures/`.
5. **Layer 5 (`paper/main.tex` + `paper/references.bib`):** 4-pass `pdflatex + bibtex` manuscript (`OVERFULL=0 WARNS=0`).

## License
MIT License.
