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
# Core Definitions for Complete j=0 Elliptic-Curve Arithmetic & GLV / Eisenstein Bounds

Exact mirror of all definitions in `Challenge.lean`.
-/

@[expose] public section

open scoped WeierstrassCurve.Projective

namespace J0CompleteGLV

abbrev shortW {R : Type*} [Zero R] (a b : R) : WeierstrassCurve.Projective R := ⟨0, 0, 0, a, b⟩

def crossBlock5M {R : Type*} [CommRing R] (A B C D E F : R) : Fin 3 → R :=
  let s := F + D; let r := B - C; let m0 := s * r; let m1 := F * C
  ![m0 + m1 + (A - s) * B, m0 + m1 + D * (E - r), m1 + A * E]

def completeAdd5M {R : Type*} [CommRing R] (a b : R) (P Q : Fin 3 → R) : Fin 3 → R :=
  let b3 := 3 * b
  let t0 := P 0 * Q 0; let t1 := P 1 * Q 1; let t2 := P 2 * Q 2
  let t3 := P 0 * Q 1 + P 1 * Q 0
  let t4 := P 0 * Q 2 + P 2 * Q 0
  let t5 := P 1 * Q 2 + P 2 * Q 1
  crossBlock5M t3 (t1 - a * t4 - b3 * t2) t5
    (a * (t0 - a * t2) + b3 * t4) (3 * t0 + a * t2) (t1 + a * t4 + b3 * t2)

def completeMixedAdd5M {R : Type*} [CommRing R] (a b : R) (P : Fin 3 → R) (x2 y2 : R) : Fin 3 → R :=
  let b3 := 3 * b
  let t0 := P 0 * x2; let t1 := P 1 * y2; let t2 := P 2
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

def tauMap {R : Type*} [CommRing R] (b β : R) (P : Fin 3 → R) : Fin 3 → R :=
  thetaIso β (psi3Iso b P)

def eisenMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + 3 * x.2 * y.2)

def eisenPow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => eisenMul (eisenPow x n) x

def eisenNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + 3 * x.1 * x.2 + 3 * x.2 ^ 2

def eisenDivTau (x : ℤ × ℤ) : ℤ × ℤ := (x.1 + x.2, -(x.1 / 3))

def eisenDivTau3 (x : ℤ × ℤ) : ℤ × ℤ := eisenDivTau (eisenDivTau (eisenDivTau x))

def eisenUnits : List (ℤ × ℤ) := [(1, 0), (-1, 0), (1, -1), (-1, 1), (-2, 1), (2, -1)]

def eisenC3 : List (ℤ × ℤ) :=
  eisenUnits.flatMap (fun u => [(1, 0), (-2, 0), (-1, -1)].map (eisenMul u))

def eisenDReg : List (ℤ × ℤ) :=
  eisenUnits.flatMap (fun u => [(1, 0), (2, 0), (1, 1), (1, -2), (2, 1), (1, 2)].map (eisenMul u))

def eisenEval : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | d :: ds => let r := eisenEval ds; (d.1 - 3 * r.2, d.2 + r.1 + 3 * r.2)

def eisenEvalBase3 : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | d :: ds => let r := eisenMul (eisenEvalBase3 ds) (-9, 6); (d.1 + r.1, d.2 + r.2)

def isTauNAF (w : ℕ) (D : List (ℤ × ℤ)) (ds : List (ℤ × ℤ)) : Prop :=
  (∀ d ∈ ds, d = (0, 0) ∨ d ∈ D) ∧
  (∀ h : ds ≠ [], ds.getLast h ≠ (0, 0)) ∧
  (∀ i j (hi : i < ds.length) (hj : j < ds.length), i < j →
    ds[i] ≠ (0, 0) → ds[j] ≠ (0, 0) → i + w ≤ j)

def twregDigit (α : ℤ × ℤ) : ℤ × ℤ :=
  (eisenDReg.find? (fun d => (α.1 - d.1) % 9 == 0 && (α.2 - d.2) % 3 == 0 &&
    (eisenDivTau3 (α.1 - d.1, α.2 - d.2)).1 % 3 != 0)).getD (0, 0)

def twregStep (α : ℤ × ℤ) : ℤ × ℤ :=
  let d := twregDigit α; eisenDivTau3 (α.1 - d.1, α.2 - d.2)

def twregState (k : ℕ) (α : ℤ × ℤ) : ℤ × ℤ := twregStep^[k] α

def twregDigits (k : ℕ) (α : ℤ × ℤ) : List (ℤ × ℤ) :=
  (List.range k).map (fun j => twregDigit (twregState j α))

def eisenAct {G : Type*} [AddCommGroup G] (τ : G → G) (α : ℤ × ℤ) (P : G) : G :=
  α.1 • P + α.2 • τ P

def hornerTauEval {G : Type*} [AddCommGroup G] (τ : G → G) (d : ℕ → ℤ × ℤ) (ℓ : ℕ) (P : G) : G :=
  let M := (ℓ + 1) / 2
  (List.range M).foldl (fun R k =>
    let m := M - 1 - k
    let rot := eisenPow (-1, 1) m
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
  !![1, 0, 0, 0, 0;
     1, 1, 1, 1, 1;
     1, -1, 1, -1, 1;
     1, ii, -1, -ii, 1;
     0, 0, 0, 0, 1]

def toom3InterpMat {R : Type*} [CommRing R] (ii half : R) : Matrix (Fin 5) (Fin 5) R :=
  let q := half * half
  !![1, 0, 0, 0, 0;
     ii, (1 - ii) * q, -(1 + ii) * q, -ii * half, ii;
     -1, half, half, 0, -1;
     -ii, (1 + ii) * q, -(1 - ii) * q, ii * half, -ii;
     0, 0, 0, 0, 1]

def toom3Mul {R : Type*} [CommRing R] (ii half : R) (a b : Fin 3 → R) : Fin 5 → R :=
  let ea : Fin 5 → R := ![a 0, a 0 + a 1 + a 2, a 0 - a 1 + a 2, a 0 + ii * a 1 - a 2, a 2]
  let eb : Fin 5 → R := ![b 0, b 0 + b 1 + b 2, b 0 - b 1 + b 2, b 0 + ii * b 1 - b 2, b 2]
  (toom3InterpMat ii half).mulVec (fun j => ea j * eb j)

end J0CompleteGLV
