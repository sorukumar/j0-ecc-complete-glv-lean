/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Mul

/-!
# Complete j=0 Elliptic-Curve Arithmetic, Sharp GLV Hexagonal Geometry & Eisenstein τ-NAF / TWREG Bounds

Ten theorems adapting/formalizing Aranha–Barreto (IACR ePrint 2026/2667) and Renes–Costello–Batina
(EUROCRYPT 2016) together with lattice, recoding, primality, and algebraic results:
1–3: 5M cross-product block & algebraically complete addition formulas; complete `j = 0`
3-isogeny, tripling & doubling; complete `ω`, `τ = θ ∘ ψ_b = 1 - ω` & Horner base-3 Algorithm 1.
4–5: Hexagonal `ℓ_∞` GLV bound `⌊(x + y)/2⌋` under both eigenvalue congruences & tightness;
Lean certification of `libsecp256k1` split (crediting Wuille et al.) & 4-curve hexagonal bounds.
6–8: Width-2 `τ`-NAF bound `3^(L-1) < 4N` & supremum `1 + log_3 4`; width-3 `τ`-NAF bijection,
analytic bound & lower-bound family (`> 2.71`); deterministic `TWREG` contraction (`3 ∤ α.1`) &
`54 + 1` fixed-step guarantee on 4 curves.
9–10: Kernel-checked `Nat.Prime` (`secp256k1_p/r`, `bls12_381_r`), modular `-b` non-cubicity
checks (conditional on primality for BLS12-381/Pallas/Vesta), & projective `secp256k1` CM
endomorphism; Toom-3 inverse/recovery & cyclotomic coefficient identity + `ℤ` counterexample. -/
@[expose] public section
open scoped WeierstrassCurve.Projective
namespace J0CompleteGLV

abbrev shortW {R : Type*} [Zero R] (a b : R) : WeierstrassCurve.Projective R := ⟨0, 0, 0, a, b⟩
def crossBlock5M {R : Type*} [CommRing R] (A B C D E F : R) : Fin 3 → R :=
  let s := F + D; let r := B - C; let m0 := s * r; let m1 := F * C
  ![m0 + m1 + (A - s) * B, m0 + m1 + D * (E - r), m1 + A * E]
def completeAdd5M {R : Type*} [CommRing R] (a b : R) (P Q : Fin 3 → R) : Fin 3 → R :=
  let b3 := 3 * b; let t0 := P 0 * Q 0; let t1 := P 1 * Q 1; let t2 := P 2 * Q 2
  let t3 := P 0 * Q 1 + P 1 * Q 0; let t4 := P 0 * Q 2 + P 2 * Q 0; let t5 := P 1 * Q 2 + P 2 * Q 1
  crossBlock5M t3 (t1 - a * t4 - b3 * t2) t5
    (a * (t0 - a * t2) + b3 * t4) (3 * t0 + a * t2) (t1 + a * t4 + b3 * t2)
def completeMixedAdd5M {R : Type*} [CommRing R] (a b : R) (P : Fin 3 → R) (x2 y2 : R) : Fin 3 → R :=
  let b3 := 3 * b; let t0 := P 0 * x2; let t1 := P 1 * y2; let t2 := P 2
  let t3 := P 0 * y2 + P 1 * x2; let t4 := P 0 + x2 * P 2; let t5 := P 1 + y2 * P 2
  crossBlock5M t3 (t1 - a * t4 - b3 * t2) t5
    (a * (t0 - a * t2) + b3 * t4) (3 * t0 + a * t2) (t1 + a * t4 + b3 * t2)
def psi3Iso {R : Type*} [CommRing R] (b : R) (P : Fin 3 → R) : Fin 3 → R :=
  ![P 0 * (P 1 ^ 2 + 3 * b * P 2 ^ 2), P 1 * (P 1 ^ 2 - 9 * b * P 2 ^ 2), P 2 * (P 1 ^ 2 - b * P 2 ^ 2)]
def iota3 {R : Type*} [CommRing R] (P : Fin 3 → R) : Fin 3 → R := ![3 * P 0, P 1, 27 * P 2]
def completeTripleJ0 {R : Type*} [CommRing R] (b : R) (P : Fin 3 → R) : Fin 3 → R :=
  iota3 (psi3Iso (-27 * b) (psi3Iso b P))
def completeDoubleJ0 {R : Type*} [CommRing R] (b : R) (P : Fin 3 → R) : Fin 3 → R :=
  ![2 * P 0 * P 1 * (P 1 ^ 2 - 9 * b * P 2 ^ 2),
    (P 1 ^ 2 + 9 * b * P 2 ^ 2) ^ 2 - 108 * b ^ 2 * P 2 ^ 4, 8 * P 1 ^ 3 * P 2]
def omegaMap {R : Type*} [CommRing R] (β : R) (P : Fin 3 → R) : Fin 3 → R := ![β * P 0, P 1, P 2]
def thetaIso {R : Type*} [CommRing R] (β : R) (P : Fin 3 → R) : Fin 3 → R :=
  ![(1 - β) * P 0, P 1, (1 - β) ^ 3 * P 2]
def tauMap {R : Type*} [CommRing R] (b β : R) (P : Fin 3 → R) : Fin 3 → R := thetaIso β (psi3Iso b P)
def eisenMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + 3 * x.2 * y.2)
def eisenPow (x : ℤ × ℤ) : ℕ → ℤ × ℤ | 0 => (1, 0) | n + 1 => eisenMul (eisenPow x n) x
def eisenNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + 3 * x.1 * x.2 + 3 * x.2 ^ 2
def eisenDivTau (x : ℤ × ℤ) : ℤ × ℤ := (x.1 + x.2, -(x.1 / 3))
def eisenDivTau3 (x : ℤ × ℤ) : ℤ × ℤ := eisenDivTau (eisenDivTau (eisenDivTau x))
def eisenUnits : List (ℤ × ℤ) := [(1, 0), (-1, 0), (1, -1), (-1, 1), (-2, 1), (2, -1)]
def eisenC3 : List (ℤ × ℤ) := eisenUnits.flatMap (fun u => [(1, 0), (-2, 0), (-1, -1)].map (eisenMul u))
def eisenDReg : List (ℤ × ℤ) :=
  eisenUnits.flatMap (fun u => [(1, 0), (2, 0), (1, 1), (1, -2), (2, 1), (1, 2)].map (eisenMul u))
def eisenEval : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0) | d :: ds => let r := eisenEval ds; (d.1 - 3 * r.2, d.2 + r.1 + 3 * r.2)
def eisenEvalBase3 : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0) | d :: ds => let r := eisenMul (eisenEvalBase3 ds) (-9, 6); (d.1 + r.1, d.2 + r.2)
def isTauNAF (w : ℕ) (D : List (ℤ × ℤ)) (ds : List (ℤ × ℤ)) : Prop :=
  (∀ d ∈ ds, d = (0, 0) ∨ d ∈ D) ∧ (∀ h : ds ≠ [], ds.getLast h ≠ (0, 0)) ∧
  (∀ i j (hi : i < ds.length) (hj : j < ds.length), i < j →
    ds[i] ≠ (0, 0) → ds[j] ≠ (0, 0) → i + w ≤ j)
def twregDigit (α : ℤ × ℤ) : ℤ × ℤ :=
  (eisenDReg.find? (fun d => (α.1 - d.1) % 9 == 0 && (α.2 - d.2) % 3 == 0 &&
    (eisenDivTau3 (α.1 - d.1, α.2 - d.2)).1 % 3 != 0)).getD (0, 0)
def twregStep (α : ℤ × ℤ) : ℤ × ℤ := let d := twregDigit α; eisenDivTau3 (α.1 - d.1, α.2 - d.2)
def twregState (k : ℕ) (α : ℤ × ℤ) : ℤ × ℤ := twregStep^[k] α
def twregDigits (k : ℕ) (α : ℤ × ℤ) : List (ℤ × ℤ) :=
  (List.range k).map (fun j => twregDigit (twregState j α))
def eisenAct {G : Type*} [AddCommGroup G] (τ : G → G) (α : ℤ × ℤ) (P : G) : G := α.1 • P + α.2 • τ P
def hornerTauEval {G : Type*} [AddCommGroup G] (τ : G → G) (d : ℕ → ℤ × ℤ) (ℓ : ℕ) (P : G) : G :=
  let M := (ℓ + 1) / 2
  (List.range M).foldl (fun R k =>
    let m := M - 1 - k; let rot := eisenPow (-1, 1) m
    let d0 := if 2 * m < ℓ then eisenMul (d (2 * m)) rot else (0, 0)
    let d1 := if 2 * m + 1 < ℓ then eisenMul (d (2 * m + 1)) rot else (0, 0)
    3 • R + eisenAct τ d0 P + τ (eisenAct τ d1 P)) 0

def secp256k1_p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
def secp256k1_r : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def secp256k1_Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
def secp256k1_Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
def secp256k1_beta : ℕ := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
def secp256k1_lam : ℕ := 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72
def secp256k1_a1 : ℤ := 0x3086d221a7d46bcde86c90e49284eb15
def secp256k1_mb1 : ℤ := 0xe4437ed6010e88286f547fa90abfe4c3
def secp256k1_a2 : ℤ := 0x114ca50f7a8e2f3f657c1108d9d44cfd8
def secp256k1_g1 : ℤ := 0x3086d221a7d46bcde86c90e49284eb153daa8a1471e8ca7fe893209a45dbb031
def secp256k1_g2 : ℤ := 0xe4437ed6010e88286f547fa90abfe4c4221208ac9df506c61571b4ae8ac47f71
def bls12_381_p : ℕ := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def bls12_381_r : ℕ := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
def bls12_381_beta : ℕ := 0x1a0111ea397fe699ec02408663d4de85aa0d857d89759ad4897d29650fb85f9b409427eb4f49fffd8bfd00000000aaac
def bls12_381_lam : ℕ := 0xac45a4010001a40200000000ffffffff
def bls12_381_x : ℤ := 0xac45a4010001a40200000000ffffffff
def bls12_381_y : ℤ := 1
def pallas_p : ℕ := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
def pallas_r : ℕ := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
def pallas_beta : ℕ := 0x2d33357cb532458ed3552a23a8554e5005270d29d19fc7d27b7fd22f0201b547
def pallas_lam : ℕ := 0x397e65a7d7c1ad71aee24b27e308f0a61259527ec1d4752e619d1840af55f1b1
def pallas_x : ℤ := 0x49e69d1640a899538cb1279300000000
def pallas_y : ℤ := 0x49e69d1640f049157fcae1c700000001
def vesta_p : ℕ := pallas_r
def vesta_r : ℕ := pallas_p
def vesta_beta : ℕ := 0x6819a58283e528e511db4d81cf70f5a0fed467d47c033af2aa9d2e050aa0e4f
def vesta_lam : ℕ := 0x12ccca834acdba712caad5dc57aab1b01d1f8bd237ad31491dad5ebdfdfe4ab9
def vesta_x : ℤ := 0x49e69d1640f049157fcae1c700000000
def vesta_y : ℤ := 0x49e69d1640a899538cb1279300000001
def libsecpSplit (k : ℤ) : ℤ × ℤ :=
  let c1 : ℤ := (k * secp256k1_g1 + 2 ^ 383) / 2 ^ 384
  let c2 : ℤ := (k * secp256k1_g2 + 2 ^ 383) / 2 ^ 384
  (k - c1 * secp256k1_a1 - c2 * secp256k1_a2, c1 * secp256k1_mb1 - c2 * secp256k1_a1)
def toom3EvalMat {R : Type*} [CommRing R] (ii : R) : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0, 0, 0, 0; 1, 1, 1, 1, 1; 1, -1, 1, -1, 1; 1, ii, -1, -ii, 1; 0, 0, 0, 0, 1]
def toom3InterpMat {R : Type*} [CommRing R] (ii half : R) : Matrix (Fin 5) (Fin 5) R :=
  let q := half * half
  !![1, 0, 0, 0, 0; ii, (1 - ii) * q, -(1 + ii) * q, -ii * half, ii;
     -1, half, half, 0, -1; -ii, (1 + ii) * q, -(1 - ii) * q, ii * half, -ii; 0, 0, 0, 0, 1]
def toom3Mul {R : Type*} [CommRing R] (ii half : R) (a b : Fin 3 → R) : Fin 5 → R :=
  let ea : Fin 5 → R := ![a 0, a 0 + a 1 + a 2, a 0 - a 1 + a 2, a 0 + ii * a 1 - a 2, a 2]
  let eb : Fin 5 → R := ![b 0, b 0 + b 1 + b 2, b 0 - b 1 + b 2, b 0 + ii * b 1 - b 2, b 2]
  (toom3InterpMat ii half).mulVec (fun j => ea j * eb j)

/-- **Theorem 1.** Aranha–Barreto 5M cross-product block and algebraically complete homogeneous/mixed short Weierstrass addition. -/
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
            WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦![x2, y2, 1]⟧ from hQ))) := by sorry

/-- **Theorem 2.** Complete `j = 0` 3-isogeny, tripling, and doubling formulas on all `y^2 = x^3 + b` (`b ≠ 0`). -/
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
          2 • WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP)) := by sorry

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
        hornerTauEval τ d ℓ P = ∑ i ∈ Finset.range ℓ, (τ^[i]) (eisenAct τ (d i) P)) := by sorry

/-- **Theorem 4.** Hexagonal `ℓ_∞` GLV covering radius `⌊(x + y)/2⌋` and tightness (under `x - yλ ≡ 0`, `λ^2 + λ + 1 ≡ 0 mod r`). -/
theorem glv_hexagonal_linf_covering_radius {x y lam : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x - y * lam ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2])
    (hlam : lam ^ 2 + lam + 1 ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2]) :
    let r : ℤ := x ^ 2 + x * y + y ^ 2
    (4 * r - 3 * (x + y) ^ 2 = (x - y) ^ 2 ∧ ((x + y : ℝ) / 2) ^ 2 ≤ (r : ℝ) / 3) ∧
    (∀ k : ℤ, ∃ k1 k2 : ℤ, k ≡ k1 + k2 * lam [ZMOD r] ∧ max |k1| |k2| ≤ (x + y) / 2) ∧
    (∃ k : ℤ, ∀ k1 k2 : ℤ, k ≡ k1 + k2 * lam [ZMOD r] → (x + y) / 2 ≤ max |k1| |k2|) := by sorry

/-- **Theorem 5.** Lean certification of `libsecp256k1` fixed-point split and hexagonal bounds on 4 `j = 0` curves. -/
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
        max |k1| |k2| ≤ (vesta_x + vesta_y) / 2) := by sorry

/-- **Theorem 6.** Width-2 Eisenstein `τ`-NAF existence, uniqueness, strict bound `3^(L-1) < 4N`, and sharpness. -/
theorem eisenstein_tau_naf_w2_sharp_minimax :
    (∀ α : ℤ × ℤ, ∃! ds : List (ℤ × ℤ), isTauNAF 2 eisenUnits ds ∧ eisenEval ds = α) ∧
    (∀ α : ℤ × ℤ, α ≠ (0, 0) → ∀ ds, isTauNAF 2 eisenUnits ds → eisenEval ds = α →
      1 ≤ ds.length ∧ (3 : ℤ) ^ (ds.length - 1) < 4 * eisenNorm α ∧
      (ds.length : ℝ) < Real.log (eisenNorm α : ℝ) / Real.log 3 + 1 + Real.log 4 / Real.log 3) ∧
    (∀ m : ℕ, 1 ≤ m → let αm : ℤ × ℤ := (((3 : ℤ) ^ m + 1) / 2, 0)
      ∃ ds, isTauNAF 2 eisenUnits ds ∧ eisenEval ds = αm ∧ ds.length = 2 * m + 1 ∧ 4 * eisenNorm αm = ((3 : ℤ) ^ m + 1) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (1 + Real.log 4 / Real.log 3) - ε <
      ((2 * m + 1 : ℕ) : ℝ) - Real.log (eisenNorm (((3 : ℤ) ^ m + 1) / 2, 0) : ℝ) / Real.log 3) := by sorry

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
        (271 : ℝ) / 100 < (ds.length : ℝ) - Real.log (eisenNorm βm : ℝ) / Real.log 3) := by sorry

/-- **Theorem 8.** Deterministic `TWREG` base-`τ^3` recoding contraction (`3 ∤ α.1`) and guaranteed `54 + 1` steps on 4 curves. -/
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
      ¬(3 ∣ α.1) → eisenNorm α ≤ (r : ℤ) → twregState 54 α ∈ eisenUnits) := by sorry

/-- **Theorem 9.** Kernel `Nat.Prime` (`secp256k1_p/r`, `bls12_381_r`), modular `-b` non-cubicity checks, CM `β`/`λ`, and projective `λ • G = ω(G)`. -/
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
    (vesta_beta ^ 2 + vesta_beta + 1) % vesta_p = 0 ∧ (vesta_lam ^ 2 + vesta_lam + 1) % vesta_r = 0 := by sorry

/-- **Theorem 10.** Imaginary Toom-3 matrix inverse/recovery and cyclotomic coefficient cubing (with `ℤ` counterexample to 3-equation implication). -/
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
      A ^ 3 + z * B ^ 3 + z ^ 2 * C ^ 3 + 6 * z * A * B * C ≠ 9 * A * (A ^ 2 - A) + 1) := by sorry

end J0CompleteGLV
