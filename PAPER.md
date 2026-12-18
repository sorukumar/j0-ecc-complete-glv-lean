# Complete $j = 0$ Elliptic-Curve Arithmetic, Sharp GLV Hexagonal Geometry, and Eisenstein $\tau$-NAF / TWREG Bounds

**Author:** Saurabh Kumar (ORCID: 0009-0004-7944-3492)  
**Lean 4 Formalization:** `j0-ecc-complete-glv-lean` (Lean `v4.35.0` + Mathlib)

---

## Abstract

In *Faster complete formulas and their application to curves with efficient endomorphisms* (IACR ePrint 2026/2667, November 2026) [AB26], Diego F. Aranha and Paulo L. Barreto introduce a 5-multiplication (5M) cross-product block reducing Renes–Costello–Batina (RCB) [RCB16] complete homogeneous addition from 12M to 11M (10M mixed), a complete $2\mathrm{S}+3\mathrm{M}$ 3-isogeny $\psi_b : E_b \to E_{-27b}$ yielding complete $4\mathrm{S}+6\mathrm{M}$ tripling on $j = 0$ curves $y^2 = x^3 + b$, an exception-free width-3 $\tau$-NAF ($\tau = 1 - \omega$) and constant-time regular `TWREG` base-$\tau^3$ scalar multiplication algorithm, an "imaginary" Toom-3 evaluation/interpolation scheme for pairing-friendly extension fields, and a cyclotomic cubing formula in $\mathbb{G}_T$.

This work delivers a complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization of **ten theorems** providing machine-checked foundations for $j = 0$ curve arithmetic (`libsecp256k1`, `BLS12-381`, `Pallas`/`Vesta`), adapting and extending [AB26] alongside prior literature ([RCB16], [CLN10], [HK13], [libsecp256k1]). Where our literature comparison does not resolve priority relative to prior work, priority is unknown:

1. **5M Cross-Product Block & Complete Addition (Theorem 1 — Adapts [AB26, §2] & [RCB16]):** Proves exact polynomial equality of Aranha–Barreto's 5M cross-product block over any commutative ring $R$, and proves algebraic completeness of the resulting homogeneous (`completeAdd5M`) and mixed (`completeMixedAdd5M`) short Weierstrass addition formulas against Mathlib's `WeierstrassCurve.Projective.Point` over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) for any curve $y^2 = x^3 + ax + b$ without rational 2-torsion ($\forall x \in K,\, x^3 + ax + b \neq 0$), covering all cases ($\mathcal{O}$, $P = Q$, $P = -Q$, $P \neq \pm Q$) with output never $(0, 0, 0)$ (writing out the direct cross terms without formalizing optimized 11M/10M multiplication schedules).
2. **Complete 3-Isogeny, Tripling & Doubling on All $j = 0$ Curves (Theorem 2 — Formalizes [AB26, §3] & [CLN10]):** Over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) and any $b \in K^\times$ (with no restriction on $p \bmod 3$ or 2-torsion), proves algebraic completeness and curve-incidence of `psi3Iso` $\psi_b : E_b \to E_{-27b}$ ($\mathcal{O} \mapsto \mathcal{O}$ and $(0 : y : 1) \mapsto \mathcal{O}$ for $y^2 = b$), exact group-law equality of `completeTripleJ0` $\iota(\psi_{-27b}(\psi_b(P))) = 3 \cdot P$, and exact group-law equality of `completeDoubleJ0` $= 2 \cdot P$ (including at $\mathcal{O}$ and 2-torsion points $Y = 0$).
3. **Complete $\omega$, $\tau = 1 - \omega$ Map & Horner Base-3 Evaluation (Theorem 3 — Formalizes [AB26, §§3–4]):** Over any field $K$ ($\mathrm{char}(K) \neq 2, 3$) with $b \neq 0$ and $\beta^2 + \beta + 1 = 0$, constructs the projective group endomorphisms $\omega(X:Y:Z) = (\beta X:Y:Z)$ and $\tau = \theta \circ \psi_b$, proves $\omega(P+Q) = \omega(P)+\omega(Q)$, $\omega^3 = \mathrm{id}$, $P + \omega(P) + \omega^2(P) = \mathcal{O}$, $\tau(P) = P - \omega(P)$, $\tau^2(P) = -3\omega(P)$, and proves exact correctness of Aranha–Barreto's Horner base-3 Algorithm 1 for arbitrary $\tau$-adic expansions.
4. **GLV Hexagonal $\ell_\infty$ Covering Radius & Tightness (Theorem 4 — Lattice Bound):** For integers $x, y > 0$ with $r = x^2 + xy + y^2$ and $\lambda \in \mathbb{Z}$ satisfying both $x - y\lambda \equiv 0 \pmod r$ and $\lambda^2 + \lambda + 1 \equiv 0 \pmod r$, proves the hexagonal identity $4r - 3(x+y)^2 = (x-y)^2 \ge 0$ (hence $((x+y)/2)^2 \le r/3$), constructive hexagonal $\ell_\infty$ GLV splitting $\max(|k_1|, |k_2|) \le \lfloor (x+y)/2 \rfloor$ for every $k \in \mathbb{Z}$, and tightness ($\exists k \\in \mathbb{Z}$ for which every split obeys $\max(|k_1|, |k_2|) \ge \lfloor (x+y)/2 \rfloor$) across all parities of $x, y$.
5. **Lean Certification of `libsecp256k1` Split & 4-Curve Hexagonal Bounds (Theorem 5 — Certification & Comparison):** Separately crediting `libsecp256k1`'s existing mathematical argument that both signed split components satisfy $|k_1|, |k_2| < 2^{128}$, certifies in Lean that `libsecp256k1`'s 384-bit fixed-point Babai split satisfies $k \equiv k_1 + k_2\lambda \pmod{r}$, $|k_1| \le \lfloor (a_1 + a_2)/2 \rfloor < 0.635386 \cdot 2^{128} < 2^{128}$, and $|k_2| \le \lfloor a_2/2 \rfloor < 0.540607 \cdot 2^{128} < 2^{128}$ for every $0 \le k < r_{\mathrm{secp}}$, compares those certified upper bounds against hexagonal $\ell_\infty$ splitting ($\le \lfloor a_2/2 \rfloor < 0.540607 \cdot 2^{128}$), and certifies hexagonal parameters and bounds for `BLS12-381`, `Pallas`, and `Vesta` (with `Pallas` and `Vesta` saturating $\sqrt{r/3}$ within $10^{-25}$).
6. **Width-2 Eisenstein $\tau$-NAF Minimax Length Bound (Theorem 6 — Priority vs. [HK13] Unknown):** Represents $\mathbb{Z}[\tau]$ ($\tau^2 = 3\tau - 3$, $N(a, b) = a^2 + 3ab + 3b^2$) as $\mathbb{Z} \times \mathbb{Z}$, proves existence and uniqueness of width-2 $\tau$-NAF, proves $3^{L-1} < 4 N(\alpha)$ ($L < \log_3 N(\alpha) + 1 + \log_3 4$) for all $\alpha \neq 0$, and proves supremum $1 + \log_3 4$ via $\alpha_m = ((3^m + 1)/2, 0)$ of length $2m + 1$ with $4 N(\alpha_m) = (3^m + 1)^2$.
7. **Width-3 Eisenstein $\tau$-NAF Existence, Uniqueness & Bounds (Theorem 7 — Mixed: formalizes [AB26, §4] + analytic & lower bounds; priority vs. [HK13] unknown):** For Aranha–Barreto's 18-element $U$-invariant digit set $C_3$, proves $\tau^3 \mid (a, b) \iff 9 \mid a \land 3 \mid b$, the bijection of $C_3$ onto the 18 coprime classes $\bmod \tau^3$, existence and uniqueness of width-3 $\tau$-NAF, the analytic upper bound $L < \log_3 N(\alpha) + 1 - 2\log_3(1 - \sqrt{7}/(3\sqrt{3}-1))$ with integer corollary $3^{L-1} < 8 N(\alpha)$, and a nearby lower-bound family $\beta_m$ ($m \ge 3$) achieving $L(\beta_m) - \log_3 N(\beta_m) > 2.71$ (optimality open).
8. **Deterministic `TWREG` Base-$\tau^3$ Contraction & `54 + 1` Fixed Step Count under $3 \nmid \alpha.1$ (Theorem 8 — Mixed: formalizes [AB26, §7] + contraction & 4-curve proof):** For the 36-element regular digit set $D_{\mathrm{reg}}$ (max norm 19), proves the two-digit pairing modulo $\tau^3$ with $\tau$-non-divisible difference quotient, proves that deterministic regular recoding preserves $3 \nmid \alpha_j.1$ whenever $3 \nmid \alpha.1$, establishes exact reconstruction and contraction $\sqrt{N(\alpha_k)} \le \sqrt{N(\alpha)}/(3\sqrt{3})^k + \sqrt{19}/(3\sqrt{3}-1)$, proves $3 \nmid \beta.1 \land N(\beta) < 4 \implies \beta \in U$, and certifies that **$54$ regular base-$\tau^3$ steps plus 1 top unit** suffice for every scalar with $3 \nmid \alpha.1$ and $N(\alpha) \le r$ across all four curves (`secp256k1`, `BLS12-381`, `Pallas`, `Vesta`) (constant-time execution is not formalized; `twregDigit` uses first-match search).
9. **Kernel-Checked Primality & Modular Endomorphism Parameters for Four $j = 0$ Curves (Theorem 9):** Proves `Nat.Prime secp256k1_p`, `Nat.Prime secp256k1_r`, and `Nat.Prime bls12_381_r` purely inside the Lean kernel (zero `native_decide`): Pocklington trees certify `secp256k1_r` and `bls12_381_r`, while a **one-step 128-bit GLV-ECPP proof** certifies `Nat.Prime secp256k1_p` by proving $a_1 \cdot G_d = \omega(mb_1 \cdot G_d)$ in $E_7(\mathbb{Z}/d\mathbb{Z})$ for any prime $d \mid p$, deducing $r \cdot G_d = \mathcal{O}$ and $r \mid |E_7(\mathbb{Z}/d\mathbb{Z})| \le 2d + 1$, ruling out any factor $d \le \sqrt{p}$. Immediately deduces $\forall x \in \mathbb{F}_p,\, x^3 + 7 \neq 0$, $r \cdot G = \mathcal{O}$, and projective $\lambda \cdot G = \omega(G)$ on `secp256k1`, together with $p \equiv 1 \pmod 3$, the modular exponentiation checks $(p-b)^{(p-1)/3} \not\equiv 1 \pmod p$ (yielding non-cubeness of $-b$ conditionally on separate primality proofs for `BLS12-381`, `Pallas`, `Vesta`), $\beta^2 + \beta + 1 \equiv 0 \pmod p$, and $\lambda^2 + \lambda + 1 \equiv 0 \pmod r$ across all four curves.
10. **Imaginary Toom-3 & Cyclotomic Coefficient Cubing (Theorem 10 — Formalizes [AB26, §§6.1, 7] + Integer Counterexample):** Over any commutative ring $R$ with $i^2 = -1$ and $2 \cdot \mathrm{half} = 1$, proves $M M^{-1} = M^{-1} M = I_5$ and exact polynomial multiplication recovery for Aranha–Barreto's imaginary Toom-3 matrices at $\{0, 1, -1, i, \infty\}$. Over any commutative ring $R$ with an arbitrary ring endomorphism $\mathrm{conj} : R \to R$ and $z \in R$, proves the coefficient cubing identity taking the three equations **together with** $A^3 + z B^3 + z^2 C^3 - 3 z A B C = 1$ as hypotheses, and proves by explicit integer witness ($A = -1, B = C = 0$, $z = 1$, $\mathrm{conj} = \mathrm{id}$) that the three equations alone do not imply the cubing formula (noting that a unitary-group interpretation requires specifying a compatible involution satisfying $\mathrm{conj}(z) = -z$).

---

## 1. Complete Projective Formulas & Horner Base-3 Evaluation (Theorems 1–3)

### 1.1 Theorem 1 (`J0CompleteGLV.cross_product_5m_block_and_complete_add`)
Over any commutative ring $R$ and $A, B, C, D, E, F \in R$, setting $s = F + D$, $r = B - C$, $m_0 = s r$, $m_1 = F C$, $m_2 = D(E - r)$, $m_3 = (A - s) B$, $m_4 = A E$, we have the exact polynomial identity
$$(m_0 + m_1 + m_3,\; m_0 + m_1 + m_2,\; m_1 + m_4) = (AB - CD,\; ED + FB,\; CF + AE).$$
Substituting this 5M cross-product block into Renes–Costello–Batina's projective short Weierstrass addition formulas on $E_{a,b} : Y^2 Z = X^3 + a X Z^2 + b Z^3$ yields algebraically complete homogeneous (`completeAdd5M`) and mixed (`completeMixedAdd5M`, for $Z_2 = 1$) formulas. (Note: `completeAdd5M` and `completeMixedAdd5M` write out the six direct cross terms `t0..t5` directly—totalling 14 multiplications before curve-parameter products—rather than formalizing optimized 11M/10M schedules.)

Over any field $K$ with $\mathrm{char}(K) \neq 2, 3$ and any $a, b \in K$ satisfying $\forall x \in K,\, x^3 + ax + b \neq 0$:
1. The discriminant is automatically nonzero: $4 a^3 + 27 b^2 \neq 0$ (if $4a^3 + 27b^2 = 0$, then $x = 0$ if $a = 0$ else $x = -3b/(2a)$ is a root of $x^3 + ax + b$, contradiction).
2. For all nonsingular projective inputs $P, Q \in E_{a,b}(K)$, $R = \texttt{completeAdd5M}\;a\;b\;P\;Q$ is never $(0, 0, 0)$, is nonsingular on $E_{a,b}$, and represents $P + Q$ in Mathlib's `WeierstrassCurve.Projective.Point` group. The exact same completeness holds for `completeMixedAdd5M`.

**Proof method (`J0CompleteGLV/CompleteECC.lean`).** Homogeneity of degree 2 in each argument reduces to affine/infinity representatives. The key algebraic factorizations eliminate all case-by-case scheme theory:
- For $P = (x_1, y_1, 1), Q = (x_2, y_2, 1)$ with $x_1 \neq x_2$: $R_Z = -(x_1 - x_2)^3 y(P - Q) \neq 0$ whenever $P - Q$ is not 2-torsion (which cannot occur since $x^3 + ax + b$ has no root in $K$).
- For $Q = -P = (x_1, -y_1, 1)$: $R_X = R_Z = 0$ and $R_Y = 8 y_1^3 y(2(-P)) \neq 0$, yielding $\mathcal{O} = (0:1:0)$.
- For $P = Q = (x_1, y_1, 1)$: $R_Z = 8 y_1^3 \neq 0$ and $(R_X/R_Z, R_Y/R_Z)$ matches the tangent-chord doubling formula. $\square$

### 1.2 Theorem 2 (`J0CompleteGLV.complete_3isogeny_tripling_and_doubling_j0`)
Over any field $K$ with $\mathrm{char}(K) \neq 2, 3$ and any $b \in K^\times$ (without assuming $p \equiv 1 \pmod 3$ or absence of 2-torsion):
1. **Complete 3-isogeny (`psi3Iso`):** $\psi_b(X, Y, Z) = (X(Y^2 + 3bZ^2),\, Y(Y^2 - 9bZ^2),\, Z(Y^2 - bZ^2))$ maps every nonsingular point of $E_b$ to a nonsingular point of $E_{-27b}$, never outputs $(0,0,0)$, fixes $(0, 1, 0)$, and maps the kernel points $(0 : y : 1)$ ($y^2 = b$) to $\mathcal{O} = (0 : 1 : 0)$.
2. **Complete tripling (`completeTripleJ0`):** With $\iota(X, Y, Z) = (3X, Y, 27Z)$, the composition $T = \iota(\psi_{-27b}(\psi_b(P)))$ never outputs $(0, 0, 0)$ and equals $3 \cdot P$ in `WeierstrassCurve.Projective.Point` for every $P \in E_b(K)$ (covering $\mathcal{O}$, 2-torsion $y = 0$, 3-torsion $x(x^3 + 4b) = 0$, and general affine points).
3. **Complete doubling (`completeDoubleJ0`):** $D(X, Y, Z) = (2XY(Y^2 - 9bZ^2),\, (Y^2 + 9bZ^2)^2 - 108 b^2 Z^4,\, 8 Y^3 Z)$ never outputs $(0, 0, 0)$ and equals $2 \cdot P$ in `WeierstrassCurve.Projective.Point` for every $P \in E_b(K)$ (mapping $Y = 0$ cleanly to $(0, 81 b^2 Z^4 - 108 b^2 Z^4, 0) = (0, -27 b^2 Z^4, 0) \sim \mathcal{O}$).

### 1.3 Theorem 3 (`J0CompleteGLV.complete_tau_map_and_horner_eval`)
Assuming in addition $\beta \in K$ with $\beta^2 + \beta + 1 = 0$:
1. $\omega(X : Y : Z) = (\beta X : Y : Z)$ and $\tau = \theta \circ \psi_b$ (where $\theta(X, Y, Z) = ((1 - \beta)X,\, Y,\, (1 - \beta)^3 Z)$) are complete projective maps inducing group endomorphisms on `WeierstrassCurve.Projective.Point` satisfying $\omega(P + Q) = \omega(P) + \omega(Q)$, $\omega^3(P) = P$, $P + \omega(P) + \omega^2(P) = \mathcal{O}$, $\tau(P) = P - \omega(P)$, and $\tau^2(P) = -3\omega(P)$.
2. For any length $\ell \in \mathbb{N}$, Eisenstein digit sequence $d : \mathbb{N} \to \mathbb{Z} \times \mathbb{Z}$, and $P \in E_b(K)$, Aranha–Barreto's Horner base-3 Algorithm 1 (`hornerTauEval`) — pairing even and odd indices $i = 2m + \delta$ and applying $\tau^2(Q) = -3\omega(Q)$ at each step — evaluates identically to $\sum_{i=0}^{\ell-1} \tau^i(d_i \cdot P)$.

---

## 2. Sharp GLV Hexagonal Geometry & `libsecp256k1` Certification (Theorems 4–5)

### 2.1 Theorem 4 (`J0CompleteGLV.glv_hexagonal_linf_covering_radius`)
Let $x, y > 0$ be integers, $r = x^2 + xy + y^2$, and $\lambda \in \mathbb{Z}$ satisfy $x - y\lambda \equiv 0 \pmod r$ and $\lambda^2 + \lambda + 1 \equiv 0 \pmod r$. The GLV kernel lattice $L = \{(u, v) \in \mathbb{Z}^2 : u + v\lambda \equiv 0 \pmod r\}$ contains the three hexagonal basis vectors
$$v_1 = (x, -y), \qquad v_2 = (x + y, x), \qquad v_3 = v_2 - v_1 = (y, x + y),$$
all of norm $x^2 + xy + y^2 = r$.
1. **Universal hexagonal identity:** $4r - 3(x + y)^2 = (x - y)^2 \ge 0$, hence $((x + y)/2)^2 \le r/3$.
2. **Constructive $\ell_\infty$ GLV splitting:** For every $k \in \mathbb{Z}$, writing $(k, 0)$ in the lattice basis $\{v_1, v_3\}$ via $r \cdot (k, 0) = k(x + y)\,v_1 + (k y)\,v_3$ (matching `J0CompleteGLV/GLVHexagonal.lean`), taking the integer quotient and remainder mod $r$, and checking the shifts corresponding to the 4 corners $\{0, v_1, v_3, v_1 + v_3 = v_2\}$ of the fundamental parallelogram always yields a lattice shift $(k_1, k_2) \equiv (k, 0) \pmod L$ with
   $$\max(|k_1|, |k_2|) \le \left\lfloor \frac{x + y}{2} \right\rfloor.$$
3. **Unconditional exact tightness (all parities):** Setting $k^* = \lfloor (x + y)/2 \rfloor + \lfloor x/2 \rfloor \lambda$, every $(k_1, k_2) \equiv (k^*, 0) \pmod L$ satisfies $\max(|k_1|, |k_2|) \ge \lfloor (x + y)/2 \rfloor$. (In coordinates $(u, v) = (k_1, k_2) - (\lfloor (x+y)/2 \rfloor, \lfloor x/2 \rfloor) \in L$, we have $u = s x + t(x + y)$ and $v = -s y + t x$ for integers $s, t$; exhausting the 6 nonzero neighbors in $\{-1, 0, 1\}^2$ and showing $|s| \ge 2$ or $|t| \ge 2$ forces $\max(|u|, |v|) \ge x + y$ gives the tight lower bound unconditionally without any parity condition on $x + y$.)

### 2.2 Theorem 5 (`J0CompleteGLV.libsecp256k1_split_lambda_certified`)
In `libsecp256k1` (`secp256k1_scalar_split_lambda`), scalars $0 \le k < r_{\mathrm{secp}}$ are decomposed using 384-bit fixed-point Babai rounding:
$$c_1 = \left\lfloor \frac{k g_1 + 2^{383}}{2^{384}} \right\rfloor, \qquad c_2 = \left\lfloor \frac{k g_2 + 2^{383}}{2^{384}} \right\rfloor, \qquad k_1 = k - c_1 a_1 - c_2 a_2, \qquad k_2 = c_1 m_{b_1} - c_2 a_1,$$
where $a_1 = \texttt{0x3086d221a7d46bcde86c90e49284eb15}$, $m_{b_1} = \texttt{0xe4437ed6010e88286f547fa90abfe4c3}$, $a_2 = a_1 + m_{b_1}$, and $g_1, g_2$ are the 384-bit scaled approximations to $m_{b_1}/r$ and $a_1/r$. Using exact integer inequalities (bounding the tiny fixed-point approximation residuals $|2^{384} m_{b_1} - r g_1|$ and $|2^{384} a_1 - r g_2|$ uniformly over $0 \le k < r$), `J0CompleteGLV/GLVHexagonal.lean` proves for **all** $0 \le k < r_{\mathrm{secp}}$:
- $k \equiv k_1 + k_2 \lambda_{\mathrm{secp}} \pmod{r_{\mathrm{secp}}}$;
- $|k_1| \le \lfloor (a_1 + a_2)/2 \rfloor < 0.635386 \cdot 2^{128} < 2^{128}$ (zero 128-bit overflow!);
- $|k_2| \le \lfloor a_2/2 \rfloor < 0.540607 \cdot 2^{128} < 2^{128}$.

Separately crediting `libsecp256k1`'s existing mathematical argument that both signed components stay below $2^{128}$, Theorem 4's hexagonal $\ell_\infty$ splitting lowers the **certified upper bound** on `secp256k1` from $0.635386 \cdot 2^{128}$ to $\lfloor a_2/2 \rfloor < 0.540607 \cdot 2^{128}$ (a $14.9\%$ reduction in the certified upper bounds; this compares the proved upper bounds rather than actual worst-case component sizes). Theorem 5 further certifies exact hexagonal decompositions $x^2 + xy + y^2 = r$ and $\ell_\infty$ bounds $\lfloor (x+y)/2 \rfloor$ on `BLS12-381`, `Pallas`, and `Vesta`, proving that `Pallas` and `Vesta` (where $|x - y| \ll x + y$) saturate the universal bound $\sqrt{r/3}$ to within a relative gap $< 10^{-25}$.

---

## 3. Eisenstein $\tau$-NAF Minimax Bounds & Deterministic `TWREG` (Theorems 6–8)

We represent Eisenstein integers $\mathbb{Z}[\tau] = \mathbb{Z}[\omega]$ ($\tau = 1 - \omega$, $\tau^2 = 3\tau - 3$) as pairs $(a, b) \in \mathbb{Z} \times \mathbb{Z}$ denoting $a + b\tau$, with norm $N(a, b) = a^2 + 3ab + 3b^2$, division by $\tau$ (when $3 \mid a$) given by $(a + b, -a/3)$, and unit group $U = \{(\pm 1, 0), (\pm 1, \mp 1), (\pm 2, \mp 1)\}$.

### 3.1 Theorem 6 (`J0CompleteGLV.eisenstein_tau_naf_w2_sharp_minimax`)
1. Every $\alpha \in \mathbb{Z}[\tau]$ admits a **unique** width-2 $\tau$-NAF expansion (digits in $U \cup \{0\}$, no two adjacent nonzero digits, no trailing zero).
2. For every $\alpha \neq 0$ with width-2 $\tau$-NAF length $L$,
   $$3^{L - 1} < 4 N(\alpha), \qquad\text{i.e.,}\qquad L < \log_3 N(\alpha) + 1 + \log_3 4.$$
   (Proved via a unified strict reverse-triangle bound: the leading term has magnitude $\ge (\sqrt{3})^{L-1}$, while the spaced tail has magnitude strictly less than $\frac{1}{3 - 1}(\sqrt{3})^{L-1} = \frac{1}{2}(\sqrt{3})^{L-1}$, leaving $\sqrt{N(\alpha)} > \frac{1}{2}(\sqrt{3})^{L-1}$.)
3. **Exact supremum sharpness:** The explicit infinite family $\alpha_m = ((3^m + 1)/2, 0)$ ($m \ge 1$) has width-2 $\tau$-NAF length $2m + 1$ and $4 N(\alpha_m) = (3^m + 1)^2$, so for every $\varepsilon > 0$ there exists $M$ such that $L(\alpha_m) - \log_3 N(\alpha_m) > (1 + \log_3 4) - \varepsilon$ for all $m \ge M$. Thus $1 + \log_3 4 \approx 2.26186$ is the **exact** minimax additive constant for width-2 Eisenstein $\tau$-NAF (priority relative to [HK13] is unknown where not resolved by direct comparison).

### 3.2 Theorem 7 (`J0CompleteGLV.eisenstein_tau_naf_w3_existence_and_bound`)
For Aranha–Barreto's 18-element $U$-invariant digit set $C_3 = U \cdot \{(1, 0), (-2, 0), (-1, -1)\}$ (norms in $\{1, 4, 7\}$):
1. $\tau^3 \mid (a, b) \iff 9 \mid a \land 3 \mid b$, and $C_3$ bijects onto the 18 coprime residue classes $(a \bmod 9, b \bmod 3)$ with $3 \nmid a$.
2. Every $\alpha \in \mathbb{Z}[\tau]$ admits a unique width-3 $\tau$-NAF (any two nonzero digits separated by at least 3 positions). Termination is proved via strong induction on $N(\alpha)$: when $3 \nmid \alpha.1$ and $N(\alpha) \ge 3$, $N((\alpha - d)/\tau^3) \le (\sqrt{N(\alpha)} + \sqrt{7})^2 / 27 < N(\alpha)$, with finite verification on $N(\alpha) \le 2$.
3. **Analytic length bound:** Setting $c_3 = 1 - \sqrt{7}/(3\sqrt{3} - 1) > 0$, every $\alpha \neq 0$ satisfies $c_3 (\sqrt{3})^{L-1} < \sqrt{N(\alpha)}$, yielding
   $$L < \log_3 N(\alpha) + 1 - 2\log_3\!\left(1 - \frac{\sqrt{7}}{3\sqrt{3} - 1}\right) \approx \log_3 N(\alpha) + 2.8152$$
   and (since $c_3^2 > 1/8$) the clean integer corollary $3^{L-1} < 8 N(\alpha)$.
4. **Explicit lower-bound family (optimality open):** For all $m \ge 3$, setting $c = (27^m - 1)/26$ and $\beta_m = (27^m - 19c, 2c)$, the alternating period-6 width-3 $\tau$-NAF with digits $(-1, -1)$ and $(-4, 3)$ has length $6m + 1$ and satisfies $L(\beta_m) - \log_3 N(\beta_m) > 271/100 = 2.71$, leaving a $\approx 0.105$-digit gap below the analytic upper bound (exact optimality / supremum equality is not established).

### 3.3 Theorem 8 (`J0CompleteGLV.twreg_constant_time_fixed_length`)
For Aranha–Barreto's 36-element regular base-$\tau^3$ digit set $D_{\mathrm{reg}} = U \cdot \{(1, 0), (2, 0), (1, 1), (1, -2), (2, 1), (1, 2)\}$ (max norm 19):
1. Each of the 18 coprime classes $\bmod \tau^3$ contains exactly two digits $d_1 \neq d_2 \in D_{\mathrm{reg}}$, and their difference quotient $(d_1 - d_2)/\tau^3$ is not divisible by $\tau$.
2. Consequently, for every $\alpha$ with $3 \nmid \alpha.1$, deterministic `TWREG` recoding uniquely selects $d_j \in D_{\mathrm{reg}}$ at every step $j$ so that $\alpha_{j+1} = (\alpha_j - d_j)/\tau^3$ satisfies $3 \nmid \alpha_{j+1}.1$, obeys exact reconstruction $\alpha = \sum_{j=0}^{k-1} d_j \tau^{3j} + \alpha_k \tau^{3k}$, and satisfies the geometric contraction bound
   $$\sqrt{N(\alpha_k)} \le \frac{\sqrt{N(\alpha)}}{(3\sqrt{3})^k} + \frac{\sqrt{19}}{3\sqrt{3} - 1}.$$
3. Any $\beta$ with $3 \nmid \beta.1$ and $N(\beta) < 4$ satisfies $N(\beta) \equiv 1 \pmod 3$, hence $N(\beta) = 1$, i.e., $\beta \in U$ (guaranteed unit top digit!).
4. Since $2^{128} / (3\sqrt{3})^{54} + \sqrt{19}/(3\sqrt{3} - 1) < 2$ (specifically $\approx 0.1636 + 1.0389 = 1.2025 < 2$), **for every scalar $\alpha$ satisfying the nondivisibility condition $3 \nmid \alpha.1$ and $N(\alpha) \le r$ on all four curves (`secp256k1`, `BLS12-381`, `Pallas`, `Vesta`), `twregState 54 α ∈ eisenUnits` holds** — certifying `54 + 1` algebraic recoding steps under $3 \nmid \alpha.1$ across all four curves. (Constant-time side-channel security is not formalized here: `twregDigit` performs a first-match `List.find?` search whose stopping index can depend on the input, and a constant-time proof requires an implementation and execution model.)

---

## 4. Certified Primality & Endomorphism Parameters (Theorem 9)

### 4.1 Theorem 9 (`J0CompleteGLV.j0_curves_certified_parameters`)
All primality and curve arithmetic statements in Theorem 9 are proved purely inside the Lean kernel (zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, building in $< 9$ seconds via explicit linear-depth proof terms):

1. **Pocklington primality trees for `secp256k1_r` and `bls12_381_r`:** Both 255/256-bit group orders have short, completely verified 8-node Pocklington certificate trees (all bases $a \le 7$, all leaf primes $\le 631$).
2. **One-step 128-bit GLV-ECPP primality proof of `secp256k1_p`:** Rather than factoring the 237-bit cofactor of $p_{\mathrm{secp}} - 1$ or formalizing Hasse's theorem, we observe that a single 128-bit projective scalar-multiplication check proves $a_1 \cdot G_d = \omega(mb_1 \cdot G_d)$ on $E_7(\mathbb{Z}/d\mathbb{Z})$ simultaneously for **every** prime divisor $d \mid p_{\mathrm{secp}}$ (using our Theorem 2 complete doubling and checked chord additions with modular inverses mod $p_{\mathrm{secp}}$). Applying Theorem 3's $P + \omega(P) + \omega^2(P) = \mathcal{O}$ gives
   $$(mb_1^2 + mb_1 a_1 + a_1^2) \cdot G_d = r_{\mathrm{secp}} \cdot G_d = \mathcal{O}.$$
   Since $G_d \neq \mathcal{O}$ and $r_{\mathrm{secp}}$ is prime, $\operatorname{ord}(G_d) = r_{\mathrm{secp}}$ divides $|E_7(\mathbb{Z}/d\mathbb{Z})|$. By the elementary 12-line injection $E_7(\mathbb{Z}/d\mathbb{Z}) \hookrightarrow \mathrm{Option}(\mathbb{Z}/d\mathbb{Z} \times \mathrm{Bool})$, we have $|E_7(\mathbb{Z}/d\mathbb{Z})| \le 2d + 1$, so $r_{\mathrm{secp}} \le 2d + 1$. If $p_{\mathrm{secp}}$ were composite, its smallest prime factor $d$ would satisfy $d^2 \le p_{\mathrm{secp}}$, yielding $(r_{\mathrm{secp}} - 1)^2 \le 4 p_{\mathrm{secp}}$, which is false ($\approx 2^{512} > 2^{258}$). Hence **`Nat.Prime secp256k1_p`**!
3. **Projective CM endomorphism & irreducibility on `secp256k1`:** Setting $d = p_{\mathrm{secp}}$ and multiplying $a_1 \cdot G = mb_1 \cdot \omega(G)$ by $u = mb_1^{-1} \bmod r_{\mathrm{secp}}$ immediately yields $\lambda_{\mathrm{secp}} \cdot G = \omega(G)$ and $r_{\mathrm{secp}} \cdot G = \mathcal{O}$ in `WeierstrassCurve.Projective.Point`. Combined with Fermat's Little Theorem and our kernel-checked non-cube certificate $(p_{\mathrm{secp}} - 7)^{(p_{\mathrm{secp}} - 1)/3} \not\equiv 1 \pmod{p_{\mathrm{secp}}}$, we deduce $\forall x \in \mathbb{F}_{p_{\mathrm{secp}}},\, x^3 + 7 \neq 0$, connecting directly to Theorem 1's completeness precondition!
4. **Four-curve modular parameter checks:** Certifies $p \equiv 1 \pmod 3$, the modular exponentiation check $(p - b)^{(p - 1)/3} \not\equiv 1 \pmod p$, $\beta^2 + \beta + 1 \equiv 0 \pmod p$, and $\lambda^2 + \lambda + 1 \equiv 0 \pmod r$ across `secp256k1`, `BLS12-381`, `Pallas`, and `Vesta`. (For `BLS12-381`, `Pallas`, and `Vesta`, primality of $p$ is outside this theorem's scope, so the field-theoretic non-cubeness conclusion is conditional on separate primality proofs.)

---

## 5. Imaginary Toom-3 & Cyclotomic Cubing with $\Phi_6$-Norm Necessity (Theorem 10)

### 5.1 Theorem 10 (`J0CompleteGLV.imaginary_toom3_and_cyclotomic_cubing`)
1. **Imaginary Toom-3 ([AB26, §6.1]):** Over any commutative ring $R$ with $i \in R$ ($i^2 = -1$) and $\mathrm{half} \in R$ ($2 \cdot \mathrm{half} = 1$), the evaluation matrix $M$ at $\{0, 1, -1, i, \infty\}$ and Aranha–Barreto's interpolation matrix $M^{-1}$ satisfy $M M^{-1} = M^{-1} M = I_5$, and `toom3Mul ii half a b` recovers the exact 5 product coefficients of $(a_0 + a_1 x + a_2 x^2)(b_0 + b_1 x + b_2 x^2)$.
2. **Cyclotomic coefficient cubing & integer counterexample ([AB26, §7]):** Over any commutative ring $R$ with an arbitrary ring endomorphism $\mathrm{conj} : R \to R$ and $z \in R$, take $A, B, C \in R$ satisfying the three coefficient equations (arising in $R[s]/(s^3 - z)$ when conjugation acts by $\mathrm{conj}$ on coefficients and sends $s \mapsto -s$):
   $$A\bar{A} = 1 - z(B\bar{C} - \bar{B}C), \qquad \bar{A}B - A\bar{B} = -z C\bar{C}, \qquad A\bar{C} + \bar{A}C = B\bar{B},$$
   **together with** the cubic norm equation $A^3 + z B^3 + z^2 C^3 - 3 z A B C = 1$. Multiplying the three relations by $A, B, C$ yields the exact coefficient cubing identity:
   $$A^3 + z B^3 + z^2 C^3 + 6 z A B C = 9 A(A^2 - \bar{A}) + 1, \quad 3(A^2 B + z A C^2 + z B^2 C) = 3(B(3A^2 - 2\bar{A}) - z C\bar{C}), \quad 3(A^2 C + A B^2 + z B C^2) = 3(C(3A^2 - 2\bar{A}) + B\bar{B}).$$
   Moreover, **the three equations alone do not imply the cubing identity**: the integer witness $(A, B, C, z) = (-1, 0, 0, 1)$ with $\mathrm{conj} = \mathrm{id}$ satisfies all three equations while violating the constant-coefficient cubing equation ($-1 \neq -17$). Note that sending $s \mapsto -s$ respects $s^3 = z$ only when $\mathrm{conj}(z) = -z$ and $\mathrm{conj}$ is an involution (both fail for $\mathrm{conj} = \mathrm{id}, z = 1$), so a unitary-group interpretation requires specifying a compatible involution and justifying any counterexample in that setting separately. In the cubic extension from $\mathbb{F}_{q^2}$ to $\mathbb{F}_{q^6}$ ($q = p^{k/6}$), the norm exponent from $\mathbb{F}_{q^6}$ to $\mathbb{F}_{q^2}$ is $q^4 + q^2 + 1 = p^{2k/3} + p^{k/3} + 1$, which is divisible by $\Phi_6(q) = q^2 - q + 1$ (unlike $q^2 + q + 1 = \Phi_3(q)$, which is coprime to $\Phi_6(q)$).

---

## 6. Scope Notes and Formalization Boundaries

- C and assembly implementations in `libsecp256k1` or `RELIC`, optimized 11M/10M multiplication schedules, hardware cycle/operation benchmarks, and constant-time execution-model proofs (`twregDigit` uses `List.find?`) are outside the scope of this algebraic formalization.
- Theorem 9 certifies `Nat.Prime` inside the Lean kernel for `secp256k1_p`, `secp256k1_r`, and `bls12_381_r`, along with `p % 3 = 1`, modular exponentiation checks `(p - b)^((p-1)/3) % p ≠ 1`, and CM $\beta / \lambda$ congruences across all four curves; primality of `bls12_381_p`, `pallas_p`, and `vesta_p` (hence field-theoretic non-cubeness of `-b` on those three curves) and the full group-order equality $|E(\mathbb{F}_p)| = \texttt{secp256k1\_r}$ are not formalized.

---

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, and independently cross-check algebraic identities and edge cases. All ten theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via multi-kernel `lake comparator --paranoid` (separate from Palomar Registry's sandboxed verification).

---

## References

- **[AB26]** D. F. Aranha, P. L. Barreto. *Faster complete formulas and their application to curves with efficient endomorphisms*. IACR Cryptology ePrint Archive 2026/2667, November 2026.
- **[RCB16]** J. Renes, C. Costello, L. Batina. *Complete addition formulas for prime order elliptic curves*. EUROCRYPT 2016, LNCS 9665, pp. 403–428, 2016.
- **[CLN10]** C. Costello, T. Lange, M. Naehrig. *Faster pairing computations on curves with high-degree twists*. PKC 2010, LNCS 6056, pp. 224–242, 2010.
- **[HK13]** C. Heuberger, D. Krenn. *Optimality of the Width-$w$ Non-adjacent Form: General Characterisation and the Case of Imaginary Quadratic Bases*. Journal de Théorie des Nombres de Bordeaux 25(2), pp. 353–386, 2013 (`arXiv:1110.0966`).
- **[GLV01]** R. P. Gallant, R. J. Lambert, S. A. Vanstone. *Faster point multiplication on elliptic curves with efficient endomorphisms*. CRYPTO 2001, LNCS 2139, pp. 190–200, 2001.
- **[XYHL26]** G. Xu, W. Yu, K. Han, P. Lu. *On efficient computations of $y^2 = x^3 + b/\mathbb{F}_p$ for primes $p \equiv 1 \pmod 3$*. IACR ePrint 2024/1906, version of September 2026.
- **[BAH26]** L. Ben Abdelghani, W. Haddaji. *Optimized final exponentiation for optimal ate pairings using cyclotomic cubing*. IACR ePrint 2026/885, 2026.
- **[Bod09]** M. Bodrato. *Notes on low degree Toom-Cook multiplication with small characteristic*. Unpublished manuscript, 2009.
- **[libsecp256k1]** P. Wuille et al. *libsecp256k1: Optimized C library for ECDSA signatures and secret/public key operations on curve secp256k1*. `src/scalar_impl.h` (`secp256k1_scalar_split_lambda`).
- **[BGH19]** S. Bowe, J. Grigg, D. Hopwood. *Recursive proof composition without a trusted setup* (Pasta curves Pallas and Vesta). IACR ePrint 2019/1021, 2019.
- **[BLS12-381]** S. Bowe. *BLS12-381: New zk-SNARK elliptic curve construction*. Electric Coin Company, 2017; IETF draft-irtf-cfrg-pairing-friendly-curves.
