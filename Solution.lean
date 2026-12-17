/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import J0CompleteGLV.Defs
import J0CompleteGLV.CompleteECC
import J0CompleteGLV.GLVHexagonal
import J0CompleteGLV.EisensteinTauNAF
import J0CompleteGLV.CurvePrimes
import J0CompleteGLV.ToomCyclotomic

/-!
# Complete Machine-Checked Proofs for Complete j=0 Elliptic-Curve Arithmetic, GLV Hexagonal Geometry & Eisenstein τ-NAF / TWREG Bounds

Exports all ten compared theorems from `Challenge.lean` with complete proofs containing no
placeholders, relying solely on standard Lean/Mathlib foundations (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open scoped WeierstrassCurve.Projective

namespace J0CompleteGLV

/-- **Theorem 1.** Aranha–Barreto 5M cross-product block and complete 11M/10M short Weierstrass addition. -/
theorem cross_product_5m_block_and_complete_add :
    (∀ (R : Type) [CommRing R] (A B C D E F : R),
      crossBlock5M A B C D E F = ![A * B - C * D, E * D + F * B, C * F + A * E]) ∧
    (∀ (K : Type) [Field K] (_ : (2 : K) ≠ 0) (_ : (3 : K) ≠ 0) (a b : K)
      (_ : ∀ x : K, x ^ 3 + a * x + b ≠ 0), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      (∀ (P Q : Fin 3 → K) (hP : (shortW a b).Nonsingular P) (hQ : (shortW a b).Nonsingular Q),
        let R := completeAdd5M a b P Q
        (R 0 ≠ 0 ∨ R 1 ≠ 0 ∨ R 2 ≠ 0) ∧ ∃ hR : (shortW a b).NonsingularLift ⟦R⟧,
          WeierstrassCurve.Projective.Point.mk hR =
            WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦P⟧ from hP) +
            WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦Q⟧ from hQ)) ∧
      (∀ (P : Fin 3 → K) (x2 y2 : K) (hP : (shortW a b).Nonsingular P) (hQ : (shortW a b).Nonsingular ![x2, y2, 1]),
        let R := completeMixedAdd5M a b P x2 y2
        (R 0 ≠ 0 ∨ R 1 ≠ 0 ∨ R 2 ≠ 0) ∧ ∃ hR : (shortW a b).NonsingularLift ⟦R⟧,
          WeierstrassCurve.Projective.Point.mk hR =
            WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦P⟧ from hP) +
            WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦![x2, y2, 1]⟧ from hQ))) :=
  cross_product_5m_block_and_complete_add_proof

/-- **Theorem 2.** Complete 2S+3M 3-isogeny, 4S+6M tripling, and 4M+4S doubling on all `j = 0` curves. -/
theorem complete_3isogeny_tripling_and_doubling_j0
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b : K) (hb : b ≠ 0) :
    (∀ (P : Fin 3 → K) (_ : (shortW 0 b).Nonsingular P), let Q := psi3Iso b P
      (Q 0 ≠ 0 ∨ Q 1 ≠ 0 ∨ Q 2 ≠ 0) ∧ (shortW 0 (-27 * b)).Nonsingular Q) ∧
    psi3Iso b ![0, 1, 0] = ![0, 1, 0] ∧
    (∀ y : K, y ^ 2 = b → ∃ hQ : (shortW 0 (-27 * b)).NonsingularLift ⟦psi3Iso b ![0, y, 1]⟧,
      WeierstrassCurve.Projective.Point.mk hQ = 0) ∧
    (∀ (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P), let T := completeTripleJ0 b P
      (T 0 ≠ 0 ∨ T 1 ≠ 0 ∨ T 2 ≠ 0) ∧ ∃ hT : (shortW 0 b).NonsingularLift ⟦T⟧,
        WeierstrassCurve.Projective.Point.mk hT =
          3 • WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP)) ∧
    (∀ (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P), let D := completeDoubleJ0 b P
      (D 0 ≠ 0 ∨ D 1 ≠ 0 ∨ D 2 ≠ 0) ∧ ∃ hD : (shortW 0 b).NonsingularLift ⟦D⟧,
        WeierstrassCurve.Projective.Point.mk hD =
          2 • WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP)) :=
  complete_3isogeny_tripling_and_doubling_j0_proof h2 h3 b hb

/-- **Theorem 3.** Complete `ω` endomorphism, `τ = θ ∘ ψ_b = 1 - ω` map, and Horner base-3 Algorithm 1. -/
theorem complete_tau_map_and_horner_eval
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0) :
    ∃ ω τ : (shortW 0 b).Point → (shortW 0 b).Point,
      (∀ (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P), let W := omegaMap β P; let T := tauMap b β P
        (W 0 ≠ 0 ∨ W 1 ≠ 0 ∨ W 2 ≠ 0) ∧ (T 0 ≠ 0 ∨ T 1 ≠ 0 ∨ T 2 ≠ 0) ∧
        (∃ hW : (shortW 0 b).NonsingularLift ⟦W⟧,
          ω (WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP)) =
            WeierstrassCurve.Projective.Point.mk hW) ∧
        (∃ hT : (shortW 0 b).NonsingularLift ⟦T⟧,
          τ (WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP)) =
            WeierstrassCurve.Projective.Point.mk hT)) ∧
      (∀ P Q : (shortW 0 b).Point, ω (P + Q) = ω P + ω Q ∧ ω (ω (ω P)) = P ∧
        P + ω P + ω (ω P) = 0 ∧ τ P = P - ω P ∧ τ (τ P) = -(3 • ω P)) ∧
      (∀ (ℓ : ℕ) (d : ℕ → ℤ × ℤ) (P : (shortW 0 b).Point),
        hornerTauEval τ d ℓ P = ∑ i ∈ Finset.range ℓ, (τ^[i]) (eisenAct τ (d i) P)) :=
  complete_tau_map_and_horner_eval_proof h2 h3 b β hb hβ

/-- **Theorem 4.** Universal hexagonal `ℓ_∞` GLV covering radius `(x + y)/2` and exact tightness. -/
theorem glv_hexagonal_linf_covering_radius {x y lam : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x - y * lam ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2])
    (hlam : lam ^ 2 + lam + 1 ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2]) :
    let r : ℤ := x ^ 2 + x * y + y ^ 2
    (4 * r - 3 * (x + y) ^ 2 = (x - y) ^ 2 ∧ ((x + y : ℝ) / 2) ^ 2 ≤ (r : ℝ) / 3) ∧
    (∀ k : ℤ, ∃ k1 k2 : ℤ, k ≡ k1 + k2 * lam [ZMOD r] ∧ max |k1| |k2| ≤ (x + y) / 2) ∧
    (∃ k : ℤ, ∀ k1 k2 : ℤ, k ≡ k1 + k2 * lam [ZMOD r] → (x + y) / 2 ≤ max |k1| |k2|) :=
  glv_hexagonal_linf_covering_radius_proof hx hy hxy hlam

/-- **Theorem 5.** Certified zero-overflow `libsecp256k1` split and hexagonal bounds on 4 `j = 0` curves. -/
theorem libsecp256k1_split_lambda_certified :
    (∀ k : ℤ, 0 ≤ k → k < (secp256k1_r : ℤ) → let (k1, k2) := libsecpSplit k
      k ≡ k1 + k2 * (secp256k1_lam : ℤ) [ZMOD (secp256k1_r : ℤ)] ∧
      |k1| ≤ (secp256k1_a1 + secp256k1_a2) / 2 ∧ 10 ^ 6 * |k1| < 635386 * 2 ^ 128 ∧ |k1| < 2 ^ 128 ∧
      |k2| ≤ secp256k1_a2 / 2 ∧ 10 ^ 6 * |k2| < 540607 * 2 ^ 128 ∧ |k2| < 2 ^ 128) ∧
    (∀ k : ℤ, ∃ k1 k2 : ℤ, k ≡ k1 + k2 * (secp256k1_lam : ℤ) [ZMOD (secp256k1_r : ℤ)] ∧
      max |k1| |k2| ≤ secp256k1_a2 / 2 ∧ 10 ^ 6 * max |k1| |k2| < 540607 * 2 ^ 128) ∧
    (bls12_381_x ^ 2 + bls12_381_x * bls12_381_y + bls12_381_y ^ 2 = (bls12_381_r : ℤ) ∧
      ∀ k : ℤ, ∃ k1 k2 : ℤ, k ≡ k1 + k2 * (bls12_381_lam : ℤ) [ZMOD (bls12_381_r : ℤ)] ∧
        max |k1| |k2| ≤ (bls12_381_x + bls12_381_y) / 2) ∧
    (pallas_x ^ 2 + pallas_x * pallas_y + pallas_y ^ 2 = (pallas_r : ℤ) ∧
      (1 - 1 / (10 : ℝ) ^ 25) * ((pallas_r : ℝ) / 3) < ((pallas_x + pallas_y : ℝ) / 2) ^ 2 ∧
      ∀ k : ℤ, ∃ k1 k2 : ℤ, k ≡ k1 + k2 * (pallas_lam : ℤ) [ZMOD (pallas_r : ℤ)] ∧
        max |k1| |k2| ≤ (pallas_x + pallas_y) / 2) ∧
    (vesta_x ^ 2 + vesta_x * vesta_y + vesta_y ^ 2 = (vesta_r : ℤ) ∧
      (1 - 1 / (10 : ℝ) ^ 25) * ((vesta_r : ℝ) / 3) < ((vesta_x + vesta_y : ℝ) / 2) ^ 2 ∧
      ∀ k : ℤ, ∃ k1 k2 : ℤ, k ≡ k1 + k2 * (vesta_lam : ℤ) [ZMOD (vesta_r : ℤ)] ∧
        max |k1| |k2| ≤ (vesta_x + vesta_y) / 2) :=
  libsecp256k1_split_lambda_certified_proof

/-- **Theorem 6.** Width-2 Eisenstein `τ`-NAF existence, uniqueness, strict bound `3^(L-1) < 4N`, and sharpness. -/
theorem eisenstein_tau_naf_w2_sharp_minimax :
    (∀ α : ℤ × ℤ, ∃! ds : List (ℤ × ℤ), isTauNAF 2 eisenUnits ds ∧ eisenEval ds = α) ∧
    (∀ α : ℤ × ℤ, α ≠ (0, 0) → ∀ ds, isTauNAF 2 eisenUnits ds → eisenEval ds = α →
      1 ≤ ds.length ∧ (3 : ℤ) ^ (ds.length - 1) < 4 * eisenNorm α ∧
      (ds.length : ℝ) < Real.log (eisenNorm α : ℝ) / Real.log 3 + 1 + Real.log 4 / Real.log 3) ∧
    (∀ m : ℕ, 1 ≤ m → let αm : ℤ × ℤ := (((3 : ℤ) ^ m + 1) / 2, 0)
      ∃ ds, isTauNAF 2 eisenUnits ds ∧ eisenEval ds = αm ∧ ds.length = 2 * m + 1 ∧ 4 * eisenNorm αm = ((3 : ℤ) ^ m + 1) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (1 + Real.log 4 / Real.log 3) - ε <
      ((2 * m + 1 : ℕ) : ℝ) - Real.log (eisenNorm (((3 : ℤ) ^ m + 1) / 2, 0) : ℝ) / Real.log 3) :=
  eisenstein_tau_naf_w2_sharp_minimax_proof

/-- **Theorem 7.** Width-3 Eisenstein `τ`-NAF `C3` bijection, termination, analytic bound, and lower-bound family. -/
theorem eisenstein_tau_naf_w3_existence_and_bound :
    (∀ α : ℤ × ℤ, (∃ q : ℤ × ℤ, α = eisenMul q (eisenPow (0, 1) 3)) ↔ (9 ∣ α.1 ∧ 3 ∣ α.2)) ∧
    eisenC3.length = 18 ∧ eisenC3.Nodup ∧ (∀ d ∈ eisenC3, eisenNorm d = 1 ∨ eisenNorm d = 4 ∨ eisenNorm d = 7) ∧
    (∀ a b : ℤ, ¬(3 ∣ a) → ∃! d, d ∈ eisenC3 ∧ (a - d.1) % 9 = 0 ∧ (b - d.2) % 3 = 0) ∧
    (∀ α : ℤ × ℤ, ∃! ds : List (ℤ × ℤ), isTauNAF 3 eisenC3 ds ∧ eisenEval ds = α) ∧
    (∀ α : ℤ × ℤ, α ≠ (0, 0) → ∀ ds, isTauNAF 3 eisenC3 ds → eisenEval ds = α →
      1 ≤ ds.length ∧ (3 : ℤ) ^ (ds.length - 1) < 8 * eisenNorm α ∧
      (ds.length : ℝ) < Real.log (eisenNorm α : ℝ) / Real.log 3 + 1 -
        2 * Real.log (1 - Real.sqrt 7 / (3 * Real.sqrt 3 - 1)) / Real.log 3) ∧
    (∀ m : ℕ, 3 ≤ m → let c : ℤ := ((27 : ℤ) ^ m - 1) / 26; let βm : ℤ × ℤ := ((27 : ℤ) ^ m - 19 * c, 2 * c)
      ∃ ds, isTauNAF 3 eisenC3 ds ∧ eisenEval ds = βm ∧ ds.length = 6 * m + 1 ∧
        (271 : ℝ) / 100 < (ds.length : ℝ) - Real.log (eisenNorm βm : ℝ) / Real.log 3) :=
  eisenstein_tau_naf_w3_existence_and_bound_proof

/-- **Theorem 8.** Constant-time `TWREG` base-`τ^3` recoding contraction and guaranteed `54 + 1` length on 4 curves. -/
theorem twreg_constant_time_fixed_length :
    eisenDReg.length = 36 ∧ eisenDReg.Nodup ∧ (∀ d ∈ eisenDReg, eisenNorm d ≤ 19) ∧
    (∀ a b : ℤ, ¬(3 ∣ a) → ∃ d1 d2 : ℤ × ℤ, d1 ∈ eisenDReg ∧ d2 ∈ eisenDReg ∧ d1 ≠ d2 ∧
      (∀ d ∈ eisenDReg, ((a - d.1) % 9 = 0 ∧ (b - d.2) % 3 = 0) ↔ (d = d1 ∨ d = d2)) ∧
      ¬(3 ∣ (eisenDivTau3 (d1.1 - d2.1, d1.2 - d2.2)).1)) ∧
    (∀ α : ℤ × ℤ, ¬(3 ∣ α.1) → ∀ k : ℕ, ¬(3 ∣ (twregState k α).1) ∧ (∀ d ∈ twregDigits k α, d ∈ eisenDReg) ∧
      α = (let s := eisenEvalBase3 (twregDigits k α); let t := eisenMul (twregState k α) (eisenPow (0, 1) (3 * k))
           (s.1 + t.1, s.2 + t.2)) ∧
      Real.sqrt (eisenNorm (twregState k α) : ℝ) ≤
        Real.sqrt (eisenNorm α : ℝ) / (3 * Real.sqrt 3) ^ k + Real.sqrt 19 / (3 * Real.sqrt 3 - 1)) ∧
    (∀ β : ℤ × ℤ, ¬(3 ∣ β.1) → eisenNorm β < 4 → eisenNorm β = 1 ∧ β ∈ eisenUnits) ∧
    (∀ r ∈ [secp256k1_r, bls12_381_r, pallas_r, vesta_r], ∀ α : ℤ × ℤ,
      ¬(3 ∣ α.1) → eisenNorm α ≤ (r : ℤ) → twregState 54 α ∈ eisenUnits) :=
  twreg_constant_time_fixed_length_proof

/-- **Theorem 9.** Machine-checked `Nat.Prime`, non-cube `-b`, CM `β`/`λ`, and projective `λ • G = ω(G)` on `secp256k1`. -/
theorem j0_curves_certified_parameters :
    Nat.Prime secp256k1_p ∧ Nat.Prime secp256k1_r ∧ Nat.Prime bls12_381_r ∧
    secp256k1_p % 3 = 1 ∧ (secp256k1_p - 7) ^ ((secp256k1_p - 1) / 3) % secp256k1_p ≠ 1 ∧
    (secp256k1_beta ^ 2 + secp256k1_beta + 1) % secp256k1_p = 0 ∧ (secp256k1_lam ^ 2 + secp256k1_lam + 1) % secp256k1_r = 0 ∧
    (∀ [Fact (Nat.Prime secp256k1_p)], (∀ x : ZMod secp256k1_p, x ^ 3 + 7 ≠ 0) ∧
      ∃ (hG : (shortW (0 : ZMod secp256k1_p) 7).NonsingularLift
          ⟦![(secp256k1_Gx : ZMod secp256k1_p), (secp256k1_Gy : ZMod secp256k1_p), 1]⟧)
        (hwG : (shortW (0 : ZMod secp256k1_p) 7).NonsingularLift
          ⟦![(secp256k1_beta : ZMod secp256k1_p) * (secp256k1_Gx : ZMod secp256k1_p), (secp256k1_Gy : ZMod secp256k1_p), 1]⟧),
        WeierstrassCurve.Projective.Point.mk hwG = secp256k1_lam • WeierstrassCurve.Projective.Point.mk hG ∧
        secp256k1_r • WeierstrassCurve.Projective.Point.mk hG = 0) ∧
    bls12_381_p % 3 = 1 ∧ (bls12_381_p - 4) ^ ((bls12_381_p - 1) / 3) % bls12_381_p ≠ 1 ∧
    (bls12_381_beta ^ 2 + bls12_381_beta + 1) % bls12_381_p = 0 ∧ (bls12_381_lam ^ 2 + bls12_381_lam + 1) % bls12_381_r = 0 ∧
    pallas_p % 3 = 1 ∧ (pallas_p - 5) ^ ((pallas_p - 1) / 3) % pallas_p ≠ 1 ∧
    (pallas_beta ^ 2 + pallas_beta + 1) % pallas_p = 0 ∧ (pallas_lam ^ 2 + pallas_lam + 1) % pallas_r = 0 ∧
    vesta_p % 3 = 1 ∧ (vesta_p - 5) ^ ((vesta_p - 1) / 3) % vesta_p ≠ 1 ∧
    (vesta_beta ^ 2 + vesta_beta + 1) % vesta_p = 0 ∧ (vesta_lam ^ 2 + vesta_lam + 1) % vesta_r = 0 :=
  j0_curves_certified_parameters_proof

/-- **Theorem 10.** Imaginary Toom-3 matrix inverse/recovery and cyclotomic cubing (with `Φ_6`-norm necessity). -/
theorem imaginary_toom3_and_cyclotomic_cubing :
    (∀ (R : Type) [CommRing R] (ii half : R), ii ^ 2 = -1 → 2 * half = 1 →
      toom3EvalMat ii * toom3InterpMat ii half = 1 ∧ toom3InterpMat ii half * toom3EvalMat ii = 1 ∧
      ∀ a b : Fin 3 → R, toom3Mul ii half a b =
        ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0, a 1 * b 2 + a 2 * b 1, a 2 * b 2]) ∧
    (∀ (R : Type) [CommRing R] (conj : R →+* R) (z A B C : R),
      A * conj A = 1 - z * (B * conj C - conj B * C) → conj A * B - A * conj B = -z * (C * conj C) →
      A * conj C + conj A * C = B * conj B → A ^ 3 + z * B ^ 3 + z ^ 2 * C ^ 3 - 3 * z * A * B * C = 1 →
      A ^ 3 + z * B ^ 3 + z ^ 2 * C ^ 3 + 6 * z * A * B * C = 9 * A * (A ^ 2 - conj A) + 1 ∧
      3 * (A ^ 2 * B + z * A * C ^ 2 + z * B ^ 2 * C) = 3 * (B * (3 * A ^ 2 - 2 * conj A) - z * (C * conj C)) ∧
      3 * (A ^ 2 * C + A * B ^ 2 + z * B * C ^ 2) = 3 * (C * (3 * A ^ 2 - 2 * conj A) + B * conj B)) ∧
    (∃ (A B C z : ℤ), A * A = 1 - z * (B * C - B * C) ∧ A * B - A * B = -z * (C * C) ∧ A * C + A * C = B * B ∧
      A ^ 3 + z * B ^ 3 + z ^ 2 * C ^ 3 + 6 * z * A * B * C ≠ 9 * A * (A ^ 2 - A) + 1) :=
  imaginary_toom3_and_cyclotomic_cubing_proof

end J0CompleteGLV
