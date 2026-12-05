# Total eight-coloring of four-colorable graphs of maximum degree at most six

Peiwei Wu and Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`). Version 2.0.2, 5 December 2026. [Zenodo v2.0.2](https://doi.org/10.5281/zenodo.24852056) · [Concept DOI (latest)](https://doi.org/10.5281/zenodo.24837865).

[Paper](four-colorable-total-coloring-d6.pdf) · [LaTeX source](four-colorable-total-coloring-d6.tex) · [GitHub release v2.0.2](https://github.com/zxcipo753/four-colorable-total-coloring-d6/releases/tag/v2.0.2) · [Complete kernel transcript](verification/lean-replay.txt)

## Theorem

Theorem 1.1 gives a total coloring with at most eight colors for every finite simple four-colorable graph of maximum degree at most six. The bound is sharp for $K_{6,6}$. The four-colorability of $K_5$-minor-free graphs and the known bounds in the other degree ranges yield Corollary 1.2. This unifies and supersedes the earlier degree-six special-case proof for [$K_5$-minor-free graphs](https://doi.org/10.5281/zenodo.24837223), and recovers the all-degree Total Coloring Conjecture for all $K_5$-minor-free graphs (including all [planar graphs](https://doi.org/10.5281/zenodo.24836232)) from a single degree-six theorem.

The Lean theorem `FourColorableTotal.totalEight` concludes that the chromatic number of the total graph on vertices and unordered edges is at most eight. Its hypotheses use Mathlib's maximum degree and ordinary four-colorability. The same source gives the equivalent chromatic-number hypothesis and expands the conclusion into the three adjacency and incidence requirements. [Formal theorem and scope audit](formal/FourColourScope.lean) · [Total-graph definition and equivalence](foundation/lean/Closure/Audit/TargetScope.lean)

## From rim rotations to the total graph

| Manuscript | Formal result |
| --- | --- |
| Lemma 3.1 | [Simultaneous clean anchors on all long rims](formal/SimultaneousRims.lean) |
| Proposition 3.2 | [Elimination of protected triangular defects in a ranked scheme](formal/ProtectedGeneral.lean) |
| Lemma 4.1 | [Physical support bound in a minimal incompatible family](formal/PentagonSupport.lean) |
| Lemma 4.2 | [Shared-target augmentation](formal/SharedRecolour.lean) and [distinct-target augmentation and separation](formal/PentagonDestination.lean) |
| Proposition 5.1 | [Density of every induced union in the actual conflict graph](formal/PhysicalDensity.lean) |
| Theorem 1.1 | [Selection, marking and total-coloring construction](formal/GeneralEight.lean) |

At a heptagonal receiver two incoming five-site groups with the same reverse terminal would need ten distinct sites. The three available terminals therefore absorb at most three groups. This is the tight case in the degree count. [Receiving-site proof](formal/GroupedSlots.lean)

## Reproduce the verification

Use Python 3.10 or later, Lean 4.35.0 and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Place the Mathlib checkout beside the unpacked release or the repository. From the release root, run

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4
git -C ../mathlib4 checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd ../mathlib4 && lake exe cache get)
python3 -B verification/verify_lean.py ../mathlib4
```

The driver verifies the frozen source digests, starts with an empty project object directory, elaborates every bundled Lean module and checks the reported axiom sets. It runs `leanchecker --verbose` on every project module, including its private declarations, and `leanchecker --fresh --verbose FourColourScope` on the endpoint with its imports. The release transcript records the individual module exits through the driver's success checks and every reported axiom set. [Frozen source manifest](verification/lean-sources.sha256) · [Reproduction driver](verification/verify_lean.py)

The optional `--trace-lemmas` flag follows the constants appearing in the compiled proof bodies from `FourColorableTotal.totalEight` to every result in the table. [Recorded proof paths](verification/proof-paths.txt)

The replay covers 126 project modules, including the 119 in the import closure of the scope audit. There are 241 distinct named axiom reports across the release. The independent Python verifier checks the printed recolorings on 100 labeled distinct-target configurations and 40 labeled shared-target configurations. The rotation check also exercises partial and complete odd-cycle squares. Both checks run as part of the reproduction command.

The `foundation/` directory contains the manuscript and verification sources of the planar construction. The general proof reuses its rotation and transversal arguments and the authors' triangle-free verification code for spoke geometry, local recoloring and counting. Version 2.0.2 refines the exposition, sharpness proof, verification summary and attribution; all 126 Lean modules, finite verifiers and kernel replay transcripts are identical to v2.0.1. Build the paper with `tectonic four-colorable-total-coloring-d6.tex`. [Surface argument](https://doi.org/10.5281/zenodo.24837190) · [First version](https://doi.org/10.5281/zenodo.24837866)

## Author contributions and use of AI

Peiwei Wu and Qian Peng developed the marked-rotation framework and asked whether its degree-six bound extended to all four-colorable graphs. They identified odd-cycle squares and five-spoke pentagon pairs as the remaining obstructions and supplied the pentagon support and distinct-target recoloring ideas. Both authors reviewed the mathematical arguments, audited the formal theorem statements and their scope, and take responsibility for the paper. Qian Peng handles correspondence.

Under the authors' direction, OpenAI Codex developed the simultaneous preparation and shared-target recoloring arguments, assembled the density proof, formalized the general-graph deductions in Lean 4, ran the finite and kernel checks, and drafted and revised the manuscript. Google Gemini assisted with independent manuscript review and LaTeX editing.

The manuscript is released under CC BY 4.0. Verification code uses the MIT license.
