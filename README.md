# On Douglas’ conjecture for $m$-Kronecker quivers

So Okada

The theorem numbers refer to the manuscript published in `kronecker-euler-sources` at commit `726a0b7c`. Read the [PDF](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.pdf) or the [TeX source](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex) there.

The [Lean project](lean/) contains the full supporting proof library. The six Challenge targets cover Theorems 1.1, 5.12, and 6.9, both claims of Theorem 7.82, and Corollary 10.12. The [mathematical account](lean/README.md) explains the scope and the conventions used in the [statements](lean/Challenge.lean) and [proofs](lean/Solution.lean). The [metadata](lean/formalization.yaml) records the sources and credits.

The [coverage notes](lean/README.md#manuscript-coverage) explain how to read the supporting declarations for Sections 1–10, including claims proved by combining results.

Run the build commands from `lean/`. For Palomar, select `lean` as the project directory. The [configuration](lean/comparator.json) lists all six targets.

## License

This project's own files are licensed under [Apache 2.0](LICENSE). Third-party files retain their respective licenses.
