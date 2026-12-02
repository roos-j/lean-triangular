# Formalization of bounds for the triangular Hilbert transform

This is a Lean 4 formalization of an $`L^3\times L^3\to L^{3/2}`$ bound for the triangular Hilbert transform.
It follows a streamlined version of the proof contained in a document [recently made public by OpenAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-maximal-triangular-Hilbert-transform-at-the-symmetric-point-September-24-2026/paper.pdf). 

The main theorems and definitions in `Defs.lean` and `Theorems.lean` were human-written.
The proof was formalized by Codex/GPT-6 Astra Light and Medium. This formalization is independent of OpenAI's formalizations. 

This theorem also gives an alternative proof for Carleson's theorem on the pointwise almost everywhere convergence of Fourier series of continuous periodic functions. The standard reduction was formalized using Claude Code Opus 5.5 Medium.

We also include $`L^{p_0}\times L^{p_1}\times L^{p_2}`$ bounds for the dyadic triangular Hilbert transform with $`1<p_0,p_1,p_2<\infty`$ and $`1/p_0+1/p_1+1/p_2=1`$. These bounds were obtained using GPT-6.2 Astra and feature a different Bellman function.