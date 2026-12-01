# Three stability questions in Shaikhet (2025)

Preprint and reproducibility files for three questions in Leonid Shaikhet's 2025 paper on stochastic differential and difference equations. The questions are grouped as PHYS-20911 in Unsolved Science. [Source paper](https://doi.org/10.3390/axioms14060452) · [Problem statement](https://unsolvedscience.org/problems/#PHYS-20911)

**Author** Davide Colleluori, Independent researcher. [ORCID](https://orcid.org/0009-0009-5145-5279)

**Preprint v1.0.0** [Zenodo, DOI 10.5281/zenodo.24703060](https://doi.org/10.5281/zenodo.24703060). [Unsolved Science submission](https://github.com/Okidoki9903/unsolved-science/pull/3095)

## Results

- **§2.** An exact fixed-delay example disproves the extension of a delay-free mean-square threshold to the delayed equation. An exponential bound for the deterministic resolvent yields a sufficient condition for time-dependent noise power, including Brownian noise and compensated Poisson jumps. The scalar renewal criterion for constant noise has antecedents in the literature cited in the preprint.
- **§3.2.** A sufficient condition for stability in probability and almost-sure exponential decay applies to the scalar Itô equation at every fixed positive delay. When the delayed drift coefficient vanishes, the condition is equivalent to Khasminskii's exact threshold. The condition for nonzero feedback is sufficient.
- **§3.3.** Exact Rademacher and Gaussian counterexamples disprove Hypothesis 1. The preprint discusses earlier Euler–Maruyama stability results that already imply counterexamples.

The article includes an analytical appendix on inequality (3.27) of Mackey and Nechaeva (1994). The manuscript is a preprint awaiting peer review. The claims concern the stated counterexamples and sufficient criteria.

## Reproduce the checks

`PHYS-20911-proof-note.md` contains the analytical proofs and sources. The PDF, its LaTeX source and file hashes are available from the release. `PHYS-20911-check-exact.py` checks the indicated constants using rational arithmetic and only the Python standard library.

```sh
python3 PHYS-20911-check-exact.py
```

The seven standalone files in `lean/` use Lean 4.36.0 and the Mathlib revision in `lake-manifest.json`. With that toolchain installed, download the pinned cache and compile each file.

```sh
lake exe cache get
for file in lean/*.lean; do
  lake env lean --trust=0 "$file" || exit 1
done
```

| Source | Scope of the Lean proof |
| --- | --- |
| `PHYS20911_Section2_SourceSDDE.lean` | Canonical Brownian and compensated Poisson integrals, stopping and the $L^2$ equation from a local solution under the stated assumptions |
| `PHYS20911_Section2_StochasticEnergy.lean` | Causal variation of constants and second-moment identity under the stated completion and Fubini hypotheses |
| `PHYS20911_Section2_KernelMultiplier.lean` | Resolvent multipliers on the ambient $L^2$ spaces |
| `PHYS20911_Section2_Renewal.lean` | Scalar fixed-delay witness, renewal implication and deterministic bounds |
| `PHYS20911_Section32_IntegratingFactor.lean` | Criterion in the integrating-factor formulation, including the exact specialization |
| `PHYS20911_Section32_ItoUniqueness.lean` | Independent pathwise uniqueness theorem for the Itô equation |
| `PHYS20911_Section33_Rademacher.lean` | Rademacher refutation and failure of stability in probability |

The bridge from the integrating-factor process to the same Itô solution predicate on all localized windows is analytical. The Gaussian refutation and the 1994 appendix are also analytical. The Lean files record their assumptions in the theorem statements. Each of the seven sources passed the Unsolved Science Lean axiom audit locally. For the largest §2 file the local audit used Lean's modular import setup to meet the local time cap. [Unsolved Science Lean checker](https://github.com/Okidoki9903/unsolved-science/blob/main/tools/lean_check.py)

## AI assistance

Davide Colleluori directed the work and is responsible for the preprint. OpenAI Codex provided substantial assistance with mathematics, literature searches, Lean formalization, and drafting and editing. Anthropic Claude Opus and Fable assisted with mathematical checks and comments on the proofs.

## Licenses

The manuscript and its LaTeX and PDF versions use [CC BY 4.0](LICENSE-PAPER). The Lean and Python sources use [Apache 2.0](LICENSE). Adapted Lean code retains its original notices. See [NOTICE](NOTICE).
