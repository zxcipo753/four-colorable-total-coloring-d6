# Total eight-coloring of four-colorable graphs of maximum degree at most six

Peiwei Wu and Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`). Version 2.0.1, 5 December 2026. [Cite this version](https://doi.org/10.5281/zenodo.24851453) · [All versions](https://doi.org/10.5281/zenodo.24837865).

[Paper](four-colorable-total-coloring-d6.pdf) · [LaTeX source](four-colorable-total-coloring-d6.tex) · [Release archive](https://github.com/zxcipo753/four-colorable-total-coloring-d6/releases/tag/v2.0.1) · [Complete kernel transcript](verification/lean-replay.txt)

## Theorem

Every finite simple graph of maximum degree at most six with a proper vertex four-coloring has a total coloring with eight colors (Theorem 1.1). The complete bipartite graph $K_{6,6}$ attains the bound. Combined with Wagner's structure theorem, the Four Color Theorem, and the known bounds for $\Delta \le 5$ and $\Delta \ge 7$, this resolves the Total Coloring Conjecture for all finite simple $K_5$-minor-free graphs—including all planar graphs—as well as the degree-six bound for every four-colorable graph on any surface or with any crossing bound (Corollary 1.2).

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

The `foundation/` directory contains the English manuscript and combinatorial verification sources of the planar construction. The general proof reuses these modules and parts of the authors' triangle-free verification package for spoke geometry, local color replacement and per-direction counting. Version 2.0.0 connects these arguments in the graph theorem above; version 2.0.1 refines the manuscript exposition and merges the full-degree $K_5$-minor-free and planar Total Coloring Conjecture corollary (Corollary 1.2) while leaving all 126 verified Lean modules unchanged. Build the manuscript with `tectonic four-colorable-total-coloring-d6.tex`. [Planar foundation](https://doi.org/10.5281/zenodo.24836232) · [Surface argument](https://doi.org/10.5281/zenodo.24837190) · [Version 1.0.0](https://doi.org/10.5281/zenodo.24837866)

## Author contributions and use of AI

Peiwei Wu and Qian Peng authored the underlying planar and surface constructions. The research brief posed the general four-colorable problem and singled out odd-cycle squares and Petersen spoke pairs. The authors' triangle-free working notes supplied the pentagon support argument and the distinct-target recoloring approach. Qian Peng handles correspondence. OpenAI Codex developed the simultaneous preparation and shared-target arguments, assembled the density proof, checked the finite certificates, and prepared the manuscript. OpenAI Codex formalized the general-graph deductions in Lean, integrated the authors' verification code and ran the kernel checks; Google Gemini assisted with independent manuscript auditing and LaTeX refinement.

The manuscript is released under CC BY 4.0. Verification code uses the MIT license.
