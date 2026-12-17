# Complete $j = 0$ Elliptic-Curve Arithmetic, Sharp GLV Hexagonal Geometry, and Eisenstein $\tau$-NAF / TWREG Bounds (Lean 4)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving ten unconditional theorems on constant-time, exception-free $j = 0$ elliptic-curve arithmetic, sharp GLV hexagonal lattice geometry, Eisenstein $\tau$-NAF and `TWREG` scalar recoding, kernel-checked curve primality, and pairing-friendly extension-field arithmetic—providing machine-checked foundations for production curve libraries (`libsecp256k1`, `RELIC`, `BLS12-381`, `Pallas`/`Vesta`) in relation to Diego F. Aranha and Paulo L. Barreto ([IACR ePrint 2026/2667](https://eprint.iacr.org/2026/2667)).

Of the ten compared theorems in [`Challenge.lean`](Challenge.lean):
- **Three formalize complete formulas and algorithms from ePrint 2026/2667 (and RCB 2016 / CLN 2010)** (Theorems 1–3: 5M cross-product block + complete 11M/10M addition, complete 2S+3M 3-isogeny / 4S+6M tripling / 4M+4S doubling, and complete $\omega$ / $\tau = 1 - \omega$ maps + Horner base-3 Algorithm 1);
- **Three combine ePrint 2026/2667 constructions with original bounds, certifications, or formal necessity clarifications** (Theorems 7, 8, and 10: width-3 $\tau$-NAF existence/uniqueness + sharp analytic upper bound & lower-bound family $> \log_3 N + 2.71$; constant-time `TWREG` recoding + geometric contraction theorem certifying `54 + 1` fixed length across 4 curves; and imaginary Toom-3 & cyclotomic cubing + formal counterexample proving necessity of the cubic $\Phi_6$-norm condition);
- **Four are original theorems** (Theorems 4, 5, 6, and 9: universal hexagonal $\ell_\infty$ GLV covering radius $\lfloor (x+y)/2 \rfloor$ with unconditional exact tightness; zero-overflow certification of `libsecp256k1`'s 384-bit fixed-point Babai split & 4-curve hexagonal bounds with `Pallas`/`Vesta` $\sqrt{r/3}$ saturation; width-2 Eisenstein $\tau$-NAF strict bound $3^{L-1} < 4N$ & exact supremum $1 + \log_3 4$; and pure-kernel Pocklington + one-step 128-bit GLV-ECPP `Nat.Prime` proofs for `secp256k1_p`, `secp256k1_r`, `bls12_381_r`, non-cube $-b$, and exact projective $\lambda \cdot G = \omega(G)$ on `secp256k1`).

## Summary of Compared Theorems

| # | Lean Declaration (`Solution.lean`) | Provenance | Formalized Statement |
|---|---|---|---|
| 1 | `J0CompleteGLV.cross_product_5m_block_and_complete_add` | **Formalizes** ePrint 2026/2667 §2 + RCB 2016 | Exact polynomial equality of the 5M cross-product block over any `CommRing R`; completeness of the resulting 11M homogeneous and 10M mixed short Weierstrass addition formulas against Mathlib's `WeierstrassCurve.Projective.Point` over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) for any curve with no rational 2-torsion ($\forall x,\, x^3 + ax + b \neq 0$), covering all cases with output never $(0, 0, 0)$. |
| 2 | `J0CompleteGLV.complete_3isogeny_tripling_and_doubling_j0` | **Formalizes** ePrint 2026/2667 §3 + CLN/EFD | Over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) and any $b \neq 0$: completeness and curve-incidence of the 2S+3M 3-isogeny $\psi_b : E_b \to E_{-27b}$ ($\mathcal{O} \mapsto \mathcal{O}$, $(0:y:1) \mapsto \mathcal{O}$); completeness and exact equality of the 4S+6M tripling $\iota(\psi_{-27b}(\psi_b(P))) = 3 \cdot P$; and completeness and exact equality of the 4M+4S doubling $= 2 \cdot P$ (including at $\mathcal{O}$ and 2-torsion $Y = 0$). |
| 3 | `J0CompleteGLV.complete_tau_map_and_horner_eval` | **Formalizes** ePrint 2026/2667 §§3–4 | Over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) with $b \neq 0$ and $\beta^2 + \beta + 1 = 0$: complete projective endomorphisms $\omega(X:Y:Z) = (\beta X:Y:Z)$ and $\tau = \theta \circ \psi_b$ satisfying $\omega(P+Q) = \omega(P)+\omega(Q)$, $\omega^3 = \mathrm{id}$, $P + \omega(P) + \omega^2(P) = \mathcal{O}$, $\tau(P) = P - \omega(P)$, $\tau^2(P) = -3\omega(P)$; and exact correctness of Horner base-3 Algorithm 1 for any $\tau$-adic expansion. |
| 4 | `J0CompleteGLV.glv_hexagonal_linf_covering_radius` | **Original** | For all integers $x, y > 0$ with $r = x^2 + xy + y^2$, $x - y\lambda \equiv 0 \pmod r$, $\lambda^2 + \lambda + 1 \equiv 0 \pmod r$: universal identity $4r - 3(x+y)^2 = (x-y)^2$ (hence $((x+y)/2)^2 \le r/3$); constructive hexagonal $\ell_\infty$ GLV splitting $\max(|k_1|, |k_2|) \le \lfloor (x+y)/2 \rfloor$ for all $k \in \mathbb{Z}$; and unconditional exact tightness for all parities of $x, y$. |
| 5 | `J0CompleteGLV.libsecp256k1_split_lambda_certified` | **Original** | Certifies `libsecp256k1`'s 384-bit fixed-point Babai split for all $0 \le k < r_{\mathrm{secp}}$: $k \equiv k_1 + k_2\lambda \pmod r$, $|k_1| \le \lfloor (a_1 + a_2)/2 \rfloor < 0.635386 \cdot 2^{128} < 2^{128}$, $|k_2| \le \lfloor a_2/2 \rfloor < 0.540607 \cdot 2^{128} < 2^{128}$ (zero 128-bit overflow); contrasts with hexagonal $\ell_\infty$ splitting ($\le 0.540607 \cdot 2^{128}$); and certifies exact hexagonal bounds for `BLS12-381`, `Pallas`, and `Vesta` (`Pallas`/`Vesta` saturating $\sqrt{r/3}$ within $10^{-25}$). |
| 6 | `J0CompleteGLV.eisenstein_tau_naf_w2_sharp_minimax` | **Original** | In $\mathbb{Z}[\tau]$ ($\tau^2 = 3\tau - 3$, $N(a,b) = a^2 + 3ab + 3b^2$): existence and uniqueness of width-2 $\tau$-NAF; strict sharp bound $3^{L-1} < 4 N(\alpha)$ ($L < \log_3 N(\alpha) + 1 + \log_3 4$) for all $\alpha \neq 0$; and exact supremum sharpness via $\alpha_m = ((3^m + 1)/2, 0)$ ($L = 2m+1$, $4N(\alpha_m) = (3^m + 1)^2$, $L - \log_3 N \to 1 + \log_3 4$). |
| 7 | `J0CompleteGLV.eisenstein_tau_naf_w3_existence_and_bound` | **Mixed** (ePrint 2026/2667 §4 + original bounds) | For $C_3$ (18 elements, norms $\in \{1, 4, 7\}$): $\tau^3 \mid (a, b) \iff 9 \mid a \land 3 \mid b$, bijection onto coprime classes $\bmod \tau^3$, existence & uniqueness of width-3 $\tau$-NAF; original analytic upper bound $L < \log_3 N(\alpha) + 1 - 2\log_3(1 - \sqrt{7}/(3\sqrt{3}-1))$ ($3^{L-1} < 8N(\alpha)$); and explicit infinite family $\beta_m$ ($m \ge 3$) achieving $L - \log_3 N > 2.71$. |
| 8 | `J0CompleteGLV.twreg_constant_time_fixed_length` | **Mixed** (ePrint 2026/2667 §7 + original contraction & 4-curve proof) | For $D_{\mathrm{reg}}$ (36 elements, max norm 19): exact 2-digit pairing $\bmod \tau^3$ with $\tau$-non-divisible difference quotient; `TWREG` invariant $3 \nmid \alpha_j.1$, exact reconstruction, and contraction $\sqrt{N(\alpha_k)} \le \sqrt{N(\alpha)}/(3\sqrt{3})^k + \sqrt{19}/(3\sqrt{3}-1)$; $3 \nmid \beta.1 \land N(\beta) < 4 \implies \beta \in U$; and unconditional `54 + 1` fixed-length certification across `secp256k1`, `BLS12-381`, `Pallas`, and `Vesta`. |
| 9 | `J0CompleteGLV.j0_curves_certified_parameters` | **Original** | Pure-kernel (zero `native_decide`) Pocklington proofs of `Nat.Prime secp256k1_r` and `Nat.Prime bls12_381_r`, one-step 128-bit GLV-ECPP proof of `Nat.Prime secp256k1_p`, $\forall x \in \mathbb{F}_{p_{\mathrm{secp}}},\, x^3 + 7 \neq 0$, exact projective $\lambda \cdot G = \omega(G)$ and $r \cdot G = \mathcal{O}$ on `secp256k1`, plus certified $p \equiv 1 \pmod 3$, non-cube $-b$, $\beta$, and $\lambda$ across all four curves. |
| 10 | `J0CompleteGLV.imaginary_toom3_and_cyclotomic_cubing` | **Mixed** (ePrint 2026/2667 §§6.1, 7 + original $\Phi_6$-norm necessity counterexample) | Exact $M M^{-1} = M^{-1} M = I_5$ and degree-$<3$ polynomial multiplication recovery for imaginary Toom-3 over any `CommRing R` with $i^2 = -1$ and $2 \cdot \mathrm{half} = 1$; exact cyclotomic cubing in $R[s]/(s^3 - z)$ under the 3 unitary-torus equations plus the cubic $\Phi_6$-norm condition $N(a) = 1$; and an explicit counterexample over $\mathbb{Z}$ (`(-1, 0, 0, 1)`) proving the cubic norm condition is strictly necessary. |

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only specification (291 lines, 22.4 KiB, zero custom `structure`/`inductive`/`class` types) stating all ten theorems.
- [`Solution.lean`](Solution.lean) — Top-level entry point exporting complete proofs of all ten theorems with no placeholders.
- `J0CompleteGLV/`:
  - [`Defs.lean`](J0CompleteGLV/Defs.lean) — Core definitions mirrored verbatim from `Challenge.lean`.
  - [`CompleteECC.lean`](J0CompleteGLV/CompleteECC.lean) — Proofs of Theorems 1, 2, and 3 (5M cross-product block, complete 11M/10M addition, complete 3-isogeny / tripling / doubling, complete $\omega$ / $\tau$ endomorphisms, Horner base-3 Algorithm 1).
  - [`GLVHexagonal.lean`](J0CompleteGLV/GLVHexagonal.lean) — Proofs of Theorems 4 and 5 (universal hexagonal $\ell_\infty$ GLV geometry, unconditional tightness, `libsecp256k1` zero-overflow certification, 4-curve bounds).
  - [`EisensteinTauNAF.lean`](J0CompleteGLV/EisensteinTauNAF.lean) — Proofs of Theorems 6, 7, and 8 (width-2 sharp minimax $\tau$-NAF, width-3 existence/uniqueness/bounds/lower-bound family, constant-time `TWREG` contraction and `54 + 1` certification on 4 curves).
  - [`CurvePrimes.lean`](J0CompleteGLV/CurvePrimes.lean) — Proof of Theorem 9 (pure-kernel Pocklington primality trees, one-step 128-bit GLV-ECPP primality proof of `secp256k1_p`, projective $\lambda \cdot G = \omega(G)$, 4-curve parameter checks).
  - [`ToomCyclotomic.lean`](J0CompleteGLV/ToomCyclotomic.lean) — Proof of Theorem 10 (imaginary Toom-3 matrix inverse/recovery and cyclotomic cubing with $\Phi_6$-norm necessity counterexample).
- [`PAPER.md`](PAPER.md) — Human-readable mathematical write-up of all proofs, discoveries, scope boundaries, and references.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar verification and v0.4 metadata manifests.
- [`CITATION.cff`](CITATION.cff) & [`.zenodo.json`](.zenodo.json) — Citation and archival metadata.

## Local Verification

Requirements: Lean 4 `v4.35.0` (installed via `elan`).

```bash
# 1. Fetch prebuilt Mathlib oleans and build all targets
lake exe cache get
lake build

# 2. Local Comparator pre-check (all 6 independent checkers)
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

All ten compared declarations compile cleanly under Lean `v4.35.0` (`lake build` exits 0 with 0 errors and 0 warnings), depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`#print axioms`), contain 0 `sorry`, 0 `admit`, and 0 `native_decide` outside `Challenge.lean`, and passed a local verification check with `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` (printing `Your solution is okay!` across all six locally invoked checkers: Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and Lean default kernel; this local check is separate from any Palomar Registry verification).

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final technical review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, and independently cross-check algebraic claims and edge cases. All ten theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against [`Challenge.lean`](Challenge.lean) via multi-kernel `lake comparator --paranoid` (separate from Palomar Registry's sandboxed verification).

## License

Licensed under the Apache License 2.0 ([LICENSE](LICENSE)).
