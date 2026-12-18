# Complete $j = 0$ Elliptic-Curve Arithmetic, Sharp GLV Hexagonal Geometry, and Eisenstein $\tau$-NAF / TWREG Bounds (Lean 4)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving ten theorems on exception-free algebraic $j = 0$ elliptic-curve arithmetic, hexagonal GLV lattice geometry, Eisenstein $\tau$-NAF and deterministic `TWREG` scalar recoding, kernel-checked curve parameters and primality, and pairing-friendly extension-field identities in relation to Diego F. Aranha and Paulo L. Barreto ([IACR ePrint 2026/2667](https://eprint.iacr.org/2026/2667)) and prior literature (Renes–Costello–Batina, Costello–Lange–Naehrig, Heuberger–Krenn, `libsecp256k1`).

Of the ten compared theorems in [`Challenge.lean`](Challenge.lean):
- **Three formalize and adapt complete formulas and algorithms from ePrint 2026/2667 (and RCB 2016 / CLN 2010)** (Theorems 1–3: 5M cross-product block + algebraically complete homogeneous/mixed short Weierstrass addition formulas without formalizing optimized 11M/10M schedules; complete $j = 0$ 3-isogeny / tripling / doubling formulas; and complete $\omega$ / $\tau = 1 - \omega$ maps + Horner base-3 Algorithm 1);
- **Three combine ePrint 2026/2667 constructions with new bounds, certifications, or hypothesis clarifications** (Theorems 7, 8, and 10: width-3 $\tau$-NAF existence/uniqueness + analytic upper bound & nearby lower-bound family $> \log_3 N + 2.71$ [optimality open]; deterministic `TWREG` recoding under $3 \nmid \alpha.1$ + contraction certifying `54 + 1` steps across 4 curves [hardware constant-time execution not formalized]; and imaginary Toom-3 & cyclotomic coefficient cubing for an arbitrary ring endomorphism $\mathrm{conj}$ + integer counterexample proving the three equations alone do not imply the cubing identity);
- **Four formalize GLV lattice bounds, `libsecp256k1` certification, width-2 $\tau$-NAF bounds, and curve primality/parameter checks** (Theorems 4, 5, 6, and 9: hexagonal $\ell_\infty$ GLV covering radius $\lfloor (x+y)/2 \rfloor$ and tightness under both congruences $x - y\lambda \equiv 0, \lambda^2 + \lambda + 1 \equiv 0 \pmod r$; Lean certification of `libsecp256k1`'s 384-bit split—crediting Wuille et al.'s existing $< 2^{128}$ argument separately—& 4-curve hexagonal bounds; width-2 Eisenstein $\tau$-NAF strict bound $3^{L-1} < 4N$ & supremum $1 + \log_3 4$ [priority relative to Heuberger–Krenn expansion theory unknown where unresolved]; and pure-kernel `Nat.Prime` proofs for `secp256k1_p`, `secp256k1_r`, `bls12_381_r`, modular $-b$ non-cubicity checks [conditional on primality for `BLS12-381`, `Pallas`, `Vesta`], and projective $\lambda \cdot G = \omega(G)$ on `secp256k1`).

## Summary of Compared Theorems

| # | Lean Declaration (`Solution.lean`) | Provenance | Formalized Statement |
|---|---|---|---|
| 1 | `J0CompleteGLV.cross_product_5m_block_and_complete_add` | **Adapts** ePrint 2026/2667 §2 + RCB 2016 | Exact polynomial equality of the 5M cross-product block over any `CommRing R`; algebraic completeness of the resulting homogeneous and mixed short Weierstrass addition formulas (`completeAdd5M`, `completeMixedAdd5M`, written with direct cross terms; 11M/10M schedules not formalized) against `WeierstrassCurve.Projective.Point` over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) with $\forall x,\, x^3 + ax + b \neq 0$. |
| 2 | `J0CompleteGLV.complete_3isogeny_tripling_and_doubling_j0` | **Formalizes** ePrint 2026/2667 §3 + CLN/EFD | Over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) and any $b \neq 0$: algebraic completeness and curve-incidence of `psi3Iso` $\psi_b : E_b \to E_{-27b}$ ($\mathcal{O} \mapsto \mathcal{O}$, $(0:y:1) \mapsto \mathcal{O}$); completeness and exact equality of `completeTripleJ0` $= 3 \cdot P$; and completeness and exact equality of `completeDoubleJ0` $= 2 \cdot P$ (including at $\mathcal{O}$ and $Y = 0$). |
| 3 | `J0CompleteGLV.complete_tau_map_and_horner_eval` | **Formalizes** ePrint 2026/2667 §§3–4 | Over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) with $b \neq 0$ and $\beta^2 + \beta + 1 = 0$: complete projective endomorphisms $\omega(X:Y:Z) = (\beta X:Y:Z)$ and $\tau = \theta \circ \psi_b$ satisfying $\omega(P+Q) = \omega(P)+\omega(Q)$, $\omega^3 = \mathrm{id}$, $P + \omega(P) + \omega^2(P) = \mathcal{O}$, $\tau(P) = P - \omega(P)$, $\tau^2(P) = -3\omega(P)$; and exact correctness of Horner base-3 Algorithm 1 for any $\tau$-adic expansion. |
| 4 | `J0CompleteGLV.glv_hexagonal_linf_covering_radius` | **Lattice bound** (priority vs. prior GLV work unknown where unresolved) | For integers $x, y > 0$ with $r = x^2 + xy + y^2$ satisfying **both** $x - y\lambda \equiv 0 \pmod r$ and $\lambda^2 + \lambda + 1 \equiv 0 \pmod r$: identity $4r - 3(x+y)^2 = (x-y)^2$ ($((x+y)/2)^2 \le r/3$); hexagonal $\ell_\infty$ GLV splitting $\max(|k_1|, |k_2|) \le \lfloor (x+y)/2 \rfloor$ for all $k \in \mathbb{Z}$; and tightness across all parities of $x, y$. |
| 5 | `J0CompleteGLV.libsecp256k1_split_lambda_certified` | **Certification & comparison** (credits `libsecp256k1` separately) | Machine-checked Lean certification of `libsecp256k1`'s 384-bit Babai split (separately crediting Wuille et al.'s existing $< 2^{128}$ argument) for all $0 \le k < r_{\mathrm{secp}}$ with refined upper bounds ($< 0.635386 \cdot 2^{128}$ and $< 0.540607 \cdot 2^{128}$), comparison of certified upper bounds against hexagonal $\ell_\infty$ splitting ($\le 0.540607 \cdot 2^{128}$), and hexagonal bounds for `BLS12-381`, `Pallas`, `Vesta`. |
| 6 | `J0CompleteGLV.eisenstein_tau_naf_w2_sharp_minimax` | **Expansion bound** (priority vs. Heuberger–Krenn unknown) | In $\mathbb{Z}[\tau]$ ($\tau^2 = 3\tau - 3$, $N(a,b) = a^2 + 3ab + 3b^2$): existence and uniqueness of width-2 $\tau$-NAF; strict bound $3^{L-1} < 4 N(\alpha)$ ($L < \log_3 N(\alpha) + 1 + \log_3 4$) for all $\alpha \neq 0$; and supremum $1 + \log_3 4$ via $\alpha_m = ((3^m + 1)/2, 0)$ ($L = 2m+1$, $4N(\alpha_m) = (3^m + 1)^2$). |
| 7 | `J0CompleteGLV.eisenstein_tau_naf_w3_existence_and_bound` | **Mixed** (ePrint 2026/2667 §4 + analytic & lower bounds; priority vs. Heuberger–Krenn unknown) | For $C_3$ (18 elements, norms $\in \{1, 4, 7\}$): $\tau^3 \mid (a, b) \iff 9 \mid a \land 3 \mid b$, bijection onto coprime classes $\bmod \tau^3$, existence & uniqueness of width-3 $\tau$-NAF; analytic upper bound $L < \log_3 N(\alpha) + 1 - 2\log_3(1 - \sqrt{7}/(3\sqrt{3}-1))$ ($3^{L-1} < 8N(\alpha)$) together with nearby lower-bound family $\beta_m$ ($m \ge 3$) exceeding $\log_3 N + 2.71$ (optimality open). |
| 8 | `J0CompleteGLV.twreg_constant_time_fixed_length` | **Mixed** (ePrint 2026/2667 §7 + contraction & 4-curve step bound) | For $D_{\mathrm{reg}}$ (36 elements, max norm 19): 2-digit pairing $\bmod \tau^3$ with $\tau$-non-divisible difference quotient; deterministic `TWREG` invariant $3 \nmid \alpha_j.1$ (for $3 \nmid \alpha.1$), reconstruction, and contraction; $3 \nmid \beta.1 \land N(\beta) < 4 \implies \beta \in U$; and `54 + 1` fixed step count for $3 \nmid \alpha.1$ and $N(\alpha) \le r$ on 4 curves (constant-time execution not formalized). |
| 9 | `J0CompleteGLV.j0_curves_certified_parameters` | **Kernel primality & parameter checks** | Pure-kernel Pocklington proofs of `Nat.Prime secp256k1_r` and `bls12_381_r`, one-step 128-bit GLV-ECPP proof of `Nat.Prime secp256k1_p`, $\forall x \in \mathbb{F}_{p_{\mathrm{secp}}},\, x^3 + 7 \neq 0$, projective $\lambda \cdot G = \omega(G)$ and $r \cdot G = \mathcal{O}$ on `secp256k1`, plus $p \equiv 1 \pmod 3$, modular exponentiation checks `(p - b)^((p-1)/3) % p ≠ 1` (non-cubeness conditional on primality for `BLS12-381`, `Pallas`, `Vesta`), $\beta$, and $\lambda$ checks. |
| 10 | `J0CompleteGLV.imaginary_toom3_and_cyclotomic_cubing` | **Mixed** (ePrint 2026/2667 §§6.1, 7 + integer counterexample) | Exact $M M^{-1} = M^{-1} M = I_5$ and degree-$<3$ multiplication recovery for imaginary Toom-3; coefficient cubing identity for an arbitrary ring endomorphism `conj` taking the 3 equations plus $A^3 + z B^3 + z^2 C^3 - 3 z A B C = 1$ as hypotheses; and integer witness `(-1, 0, 0, 1)` (`conj = id`) showing the 3 equations alone do not imply the cubing identity. |

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only specification (291 lines, 22.4 KiB, zero custom `structure`/`inductive`/`class` types) stating all ten theorems.
- [`Solution.lean`](Solution.lean) — Top-level entry point exporting complete proofs of all ten theorems with no placeholders.
- `J0CompleteGLV/`:
  - [`Defs.lean`](J0CompleteGLV/Defs.lean) — Core definitions mirrored verbatim from `Challenge.lean`.
  - [`CompleteECC.lean`](J0CompleteGLV/CompleteECC.lean) — Proofs of Theorems 1, 2, and 3 (5M cross-product block, algebraically complete addition formulas, complete 3-isogeny / tripling / doubling, complete $\omega$ / $\tau$ endomorphisms, Horner base-3 Algorithm 1).
  - [`GLVHexagonal.lean`](J0CompleteGLV/GLVHexagonal.lean) — Proofs of Theorems 4 and 5 (universal hexagonal $\ell_\infty$ GLV geometry, unconditional tightness, `libsecp256k1` zero-overflow certification, 4-curve bounds).
  - [`EisensteinTauNAF.lean`](J0CompleteGLV/EisensteinTauNAF.lean) — Proofs of Theorems 6, 7, and 8 (width-2 $\tau$-NAF minimax bound, width-3 existence/uniqueness/analytic & lower bounds, deterministic `TWREG` contraction and `54 + 1` step guarantee under $3 \nmid \alpha.1$ on 4 curves).
  - [`CurvePrimes.lean`](J0CompleteGLV/CurvePrimes.lean) — Proof of Theorem 9 (pure-kernel Pocklington primality trees, one-step 128-bit GLV-ECPP primality proof of `secp256k1_p`, projective $\lambda \cdot G = \omega(G)$, 4-curve parameter checks).
  - [`ToomCyclotomic.lean`](J0CompleteGLV/ToomCyclotomic.lean) — Proof of Theorem 10 (imaginary Toom-3 matrix inverse/recovery and cyclotomic coefficient cubing with integer counterexample to implication from the 3 equations alone).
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
