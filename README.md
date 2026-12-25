# Drops in the completeness thresholds of positive powers

[Problem 345](https://erdosproblemaday.com/problem/345) · [The authors' paper](https://github.com/Ghuffy1/erdos345/blob/78012848fd02d20ffd2d2dec70fdc7408483f201/paper/erdos345-proof.pdf) · [Lean targets](Bridge.lean) · [Quantitative bound](Drops.lean) · [Public check](https://github.com/Javilop/erdos-345-verification/actions/workflows/verify.yml)

Write $T(k)$ for the least integer from which **every** integer, including the threshold itself, is a sum of distinct positive $k$th powers. The empty sum counts. Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer proved that $T(k+1)<T(k)$ infinitely often. The four authors report equal contributions to the mathematics and Lean formalization in [their attribution statement](https://github.com/Ghuffy1/erdos345/blob/9716b8cfb389ee41c693ec87cf13c28d2f70ad6d/AUTHORS.md), which also describes their extensive use of OpenAI tools, including Codex. [Their own check](https://github.com/Ghuffy1/erdos345/blob/9716b8cfb389ee41c693ec87cf13c28d2f70ad6d/verification/REPORT.md) was run on the same source revision.

## A consequence for the size of the drop

The [concluding theorem](https://github.com/Ghuffy1/erdos345/blob/78012848fd02d20ffd2d2dec70fdc7408483f201/Erdos345/Conclusion.lean) establishes the qualitative answer. Here we also extract the following quantitative consequence of the authors' intermediate estimates. There are infinitely many $i$ at least two with

$$
T(i) > T(i+1)\exp\!\left(1536\,(1+\log(2i))^8\right).
$$

The proof of `Drops.adjacent` compares a large lower bound at $t+1$ to the upper bound at a suitable $k$ in the same dyadic interval. The difference between the logarithms exceeds the length of the interval times a common lower bound for the desired step. Summing consecutive differences therefore gives at least one such step. This yields `FC345.quantitative`. The constant is convenient for the estimates already available in Lean. No claim of optimality or priority is made for this corollary.

## What this repository checks

The verification and the extra deduction are by Javi Lopez with OpenAI Codex. The verifier fetches the published development at [7801284](https://github.com/Ghuffy1/erdos345/tree/78012848fd02d20ffd2d2dec70fdc7408483f201). The proof of the original problem belongs to the four authors. For the distinction between their paper's use of Fan and Pollack and the prime-distribution argument formalized in Lean, see [the authors' explanation](https://github.com/Ghuffy1/erdos345/blob/78012848fd02d20ffd2d2dec70fdc7408483f201/PAPER_AND_FORMALIZATION.md). Their [third-party credits](https://github.com/Ghuffy1/erdos345/blob/78012848fd02d20ffd2d2dec70fdc7408483f201/THIRD_PARTY.md) include the Kneser formalization of Mantas Bakšys and Yaël Dillies and OpenAI's formalization of prime distribution.

[Bridge.lean](Bridge.lean) transfers the main theorem, the positive-power completeness variant and both first-power checks to [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/1076d77b36b87e3b467fa87052a97951773191e9/FormalConjectures/ErdosProblems/345.lean) definitions specialized to natural numbers. The proof uses definitional equality for the main transfer. It also shows that $T(1)=0$ and that for $k$ at least two the largest missing integer is exactly $T(k)-1$. This resolves the convention at the lower end.

## Reproduction

Use the Lean version in [lean-toolchain](lean-toolchain), Python 3, Git and network access. From a clean checkout run `python3 -u verify.py`. Use a fresh checkout for each build. The generated material stays under `.work/`.

* Compare 356 SHA-256 digests, including all 353 upstream Lean modules in the dependency closure of the concluding theorem. The upstream implementation is fetched at build time under its original terms.
* Check the dependency order, statement and definition correspondence and ten deliberately altered source comparisons. The option `--sources-only` stops after these checks.
* Compile the proof, [Drops.lean](Drops.lean), [Bridge.lean](Bridge.lean) and [Review345.lean](Review345.lean). Check 18 axiom reports against propositional extensionality, classical choice and the quotient axiom. Exercise the report parser on two bad inputs.
* Require 21 altered applications of proof terms to fail with type mismatches at the designated lines. This checks sensitivity to the signature. It makes no claim that each altered proposition is false.
* Replay all imports with `leanchecker --fresh -v Review345`.

See [NOTICE](NOTICE) for sources and licensing.
