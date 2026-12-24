# Meyniel’s conjecture up to a logarithmic factor

**Sebastian Siebertz and Alexandra Wesolek**

For every finite connected simple graph on $n\ge 2$ vertices, we prove

$$
c(G)\le \sqrt{n}\,\ln n+O((\ln n)^2).
$$

The proof gives a deterministic rule for choosing the moves of the cops. The Lean theorem supplies the explicit upper bound $\sqrt{n}\,\ln n+99000(\ln n)^2$.

## Paper

The [Zenodo preprint](https://doi.org/10.5281/zenodo.25604552) is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Read the [manuscript](output/pdf/meyniel-deterministic.pdf) or open the [LaTeX source](output/pdf/meyniel-deterministic.tex). The figures and bibliography are part of the source. With TeX Live installed, build the paper from the repository root with

```sh
cd output/pdf
latexmk -pdf -halt-on-error meyniel-deterministic.tex
```

## Formal proof

The main theorem is [`Pursuit.meyniel_logarithmic`](lean/MeynielLog.lean). The [Lean guide](lean/README.md) explains the game rules, the proof structure and the verification steps. The project pins Lean and Mathlib to version 4.37.1.

To check the [exported proof](output/lean/meyniel-logarithmic.ndjson.gz) with the specified Lean toolchain, run these commands from the repository root. This check needs no Mathlib download.

```sh
cd lean
./replay.sh
```

To rebuild from source, run `./verify.sh` in the same directory. Both scripts accept `--nanoda` for a second check with Nanoda. The repository includes the [verification log](lean/verification.txt) and [checksums](lean/SHA256SUMS).
