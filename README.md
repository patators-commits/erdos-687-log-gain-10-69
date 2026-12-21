# Improved logarithmic gain ($2 + 10/69$) for unrestricted prime coverings and Jacobsthal's function

[![Palomar PALOMAR-2026-12-21-000035](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000035.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000035&version=1)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460632.svg)](https://doi.org/10.5281/zenodo.25460632)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Registered in the [Palomar Registry](https://palomar-registry.org/) as **[`PALOMAR-2026-12-21-000035` (`v1`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000035&version=1)** (`trust: high`, pinned verified commit [`de8c92c9fa41f922f257d6b8001cf3f09df9b1d4`](https://github.com/PalomarArchive/patators-commits--erdos-687-log-gain-10-69--144011a12d8b/tree/de8c92c9fa41f922f257d6b8001cf3f09df9b1d4)).

Choose one residue class modulo each prime up to $x$. If $Y(x)$ denotes the greatest length of an interval $[1, y]$ covered by their union (**Erdős Problem #687**), we prove unconditionally in Lean 4 (`0 sorry`):

$$Y(x) \;\ll\; \frac{x^2}{(\log x)^{2 + 10/69}}.$$

We also prove unconditionally for the maximal Jacobsthal function $h(k)$ over positive moduli with at most $k$ distinct prime factors (**Erdős Problem #970**):

$$h(k) \;\ll\; \frac{k^2}{(\log k)^{10/69}}.$$

Since $\frac{10}{69} \approx 0.14493 > \frac{1}{7} > \frac{1}{8} = 0.125$, both theorems strictly improve the exponent $2 + \frac{1}{8}$ (and $\frac{1}{8}$) of Rahil Banthia's [`PALOMAR-2026-12-04-000091`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000091) and [`FormalConjectures/ErdosProblems/{687,970}.lean`](https://github.com/google-deepmind/formal-conjectures).

Companion research paper (with zero-dependency Python exact rational verification script):
- **Zenodo DOI:** [`10.5281/zenodo.25460632`](https://doi.org/10.5281/zenodo.25460632) ([`https://zenodo.org/records/25460632`](https://zenodo.org/records/25460632))

## Mathematical Improvements Formalized

Building directly on OpenAI's quantitative survivor framework (`deps/OAI/NumberTheory/Jacobsthal`) and Banthia's transfer architecture (`JacobsthalLogGain/`):

1. **Closed-form fifth and sixth omission-loss bounds ([`TailMassClosed.lean`](JacobsthalLogGain/TailMassClosed.lean)):** Evaluates `scalarTailMass 2 0 2` and `scalarTailMass 3 0 2` in closed form in $\mathbb{Q}[\log 2]$ via the recurrence `scalarTailMass_succ`, pushing the factorial tail majorant to $m \ge 7$ and raising the formalized survivor integral bound from $I > 0.3328$ to $I > 0.3585$.
2. **Closed-form `[2, 4]` even saving and `[3, 5]` Buchstab odd saving ([`SharpCostMassBound.lean`](JacobsthalLogGain/SharpCostMassBound.lean)):** Combines `gamma_le_shifted 40` ($40 + \frac{1}{2} = \frac{3^4}{2} \implies A = 2e^\gamma < 3.5624$), a closed-form degree-5 Taylor lower bound for $d_1(s) = \frac{1}{s} - \log(1 + \frac{1}{s})$ integrated analytically against $\phi_{\mathrm{e}}(s)$ on $[2, 4]$, and a six-step antitone Buchstab lower bound for $\phi_{\mathrm{o}}(s)$ on $[3, 5]$ at $\{2, 3, 5\}$-smooth shifted nodes $\{3, \frac{13}{4}, \frac{7}{2}, \frac{11}{3}, \frac{34}{9}, 4, 5\}$, lowering the formalized cost mass from $M_g < 4.853$ to $M_g < 4.614$.
3. **Exact arithmetic match at $P = 2.001$ ([`ReferenceTenSixtyNinths.lean`](JacobsthalLogGain/ReferenceTenSixtyNinths.lean)):** Establishes $Q(1/100) = -\frac{1}{100} + \frac{2I}{M_g} > 0.1453 > 0.1452$, and since $\frac{2001}{1000} \cdot \frac{5}{69} = \frac{29 \cdot 5}{1000} = 0.145 < 0.1452$, transfers $\kappa = \frac{5}{69}$ ($2\kappa = \frac{10}{69}$) to both $Y(x)$ and $h(k)$.

## Build & Verify

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

Author: **Aleksei Voskresenskii** (Alex Wold, ORCID [`0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704)). Released under [Apache-2.0](LICENSE); upstream attributions and licenses are preserved in [NOTICE](NOTICE).
