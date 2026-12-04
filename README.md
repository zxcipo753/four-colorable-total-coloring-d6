# Total eight-coloring of four-colorable graphs of maximum degree at most six

Peiwei Wu and Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`). Version 1.0.0, 5 December 2026. [Cite the Zenodo version](https://doi.org/10.5281/zenodo.24837866).

[Read the paper](four-colorable-total-coloring-d6.pdf) · [LaTeX source](four-colorable-total-coloring-d6.tex) · [Release and verification archive](https://github.com/zxcipo753/four-colorable-total-coloring-d6/releases/tag/v1.0.0)

## Result

If a finite simple graph admits a proper vertex four-coloring and has maximum degree at most six, its vertices and edges admit a proper total coloring with eight colors. The complete bipartite graph $K_{6,6}$ attains the bound. There is no embedding or density hypothesis.

Section 3 identifies the entire companion cycle of a rim whose every preparation chord can carry the other active color. The companion can be fixed independently. Sections 4 and 5 treat the two possible ways a pentagon can send five spokes in each of two directions to pentagonal targets. Explicit recolorings exclude both configurations in a maximum partial coloring. Each remaining pentagon with excess degree sends five incidences to a longer rim, which supplies the required bound on every induced union of parts.

## Verification

The general graph theorem is proved in the paper. The new Lean replay checks the whole-component and simultaneous-choice lemmas, the cyclic index separation, the degree and slot counts, and the three normalized recolorings. The application of these lemmas to an arbitrary extremal scheme and the connection to the inherited marking construction are mathematical proofs in the manuscript. The previously formalized graph-level theorem in the foundation has an excluded-subdivision hypothesis.

The finite verifier tests the printed table on 100 labeled distinct-target configurations and 40 labeled shared-target configurations. It keeps the exterior palette restrictions at every vertex. The rotation verifier exercises whole and partial odd-cycle squares. Run with Python 3.10 or later from the repository root.

```sh
python3 -B verification/verify_forks.py
python3 -B verification/verify_rotations.py
python3 -B foundation/verify_marking.py
python3 -B foundation/lean/Closure/verify_paths.py
```

For Lean 4.35.0, use Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With its toolchain available on PATH, the following commands rebuild the two new modules and the complete bundled combinatorial foundation, respectively, from source in fresh temporary directories.

```sh
git clone https://github.com/leanprover-community/mathlib4.git
git -C mathlib4 checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd mathlib4 && lake exe cache get)
python3 -B verification/verify_lean.py mathlib4
python3 -B foundation/verify_lean.py mathlib4
```

The versioned new-module replay checks ten declarations and replays both compiled modules with `leanchecker`. The three recolorings use no axioms. [Kernel transcript](verification/lean-replay.txt) · [Finite checks](verification/finite-checks.txt)

The `foundation/` directory carries the English manuscript, combinatorial Lean sources and Python verifiers from the planar construction. The planar embedding and Four Color Theorem packages in that separate release are not prerequisites for this proof. [Planar foundation v1.0.3](https://doi.org/10.5281/zenodo.24836232) · [Surface argument v1.0.0](https://doi.org/10.5281/zenodo.24837190)

Build the paper using `tectonic four-colorable-total-coloring-d6.tex`.

## Author contributions and use of AI

Peiwei Wu and Qian Peng authored the underlying planar and surface constructions. The research brief posed the general four-colorable problem and singled out odd-cycle squares and Petersen spoke pairs. The authors' triangle-free working notes supplied the pentagon support argument and the distinct-target recoloring approach. Qian Peng handles correspondence. OpenAI Codex developed the simultaneous preparation and shared-target arguments, assembled the density proof, checked the finite certificates, and prepared the manuscript and verification package.

The manuscript is released under CC BY 4.0. Verification code uses the MIT license.
