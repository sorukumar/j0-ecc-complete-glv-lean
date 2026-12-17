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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
meta import Lean

/-!
# Certified Primality & Endomorphism Parameters for Four `j = 0` Curves (Theorem 9)

Proves `j0_curves_certified_parameters_proof` completely inside the Lean kernel via explicit
linear-depth proof terms (zero recursive kernel reductions, zero extra foundational assumptions):
- Explicit binary square-and-multiply proof builder (`prove_pow_mod`, `prove_pow_mod_ne_one`)
  and Pocklington primality criterion (`prime_of_pocklington`), certifying `Nat.Prime secp256k1_r`
  and `Nat.Prime bls12_381_r`.
- One-step GLV-ECPP primality proof of `Nat.Prime secp256k1_p`: explicit 128-bit projective
  double-and-add proof terms prove `a₁ • G_d = ω(mb₁ • G_d)` in `E₇(ZMod d)` for every prime
  divisor `d ∣ secp256k1_p`, implying `secp256k1_r • G_d = 0`,
  `secp256k1_r ∣ |E₇(ZMod d)| ≤ 2d + 1`, hence `Nat.Prime secp256k1_p`.
- Immediate deduction of the exact projective CM endomorphism relation
  `secp256k1_lam • G = ω(G)`, `secp256k1_r • G = 0`, and `∀ x : ZMod secp256k1_p, x³ + 7 ≠ 0`.
- Certified `p % 3 = 1`, non-cube `-b`, `β² + β + 1 ≡ 0 (mod p)`, and
  `λ² + λ + 1 ≡ 0 (mod r)` for `secp256k1`, `BLS12-381`, `Pallas`, and `Vesta`.
-/

@[expose] public section

open scoped WeierstrassCurve.Projective

namespace J0CompleteGLV

/-! ## Explicit Binary Modular Exponentiation & Pocklington Criterion -/

private lemma pow_mod_zero (a m : ℕ) : a ^ 0 % m = 1 % m := by simp

private lemma pow_mod_even {a e' e m q r : ℕ} (he : 2 * e' = e) (hq : a ^ e' % m = q)
    (hr : (q * q) % m = r) : a ^ e % m = r := by
  rw [← he, mul_comm, pow_mul, pow_two, Nat.mul_mod, hq, hr]

private lemma pow_mod_odd {a e' e m q q2 r : ℕ} (he : 2 * e' + 1 = e) (hq : a ^ e' % m = q)
    (hq2 : (q * q) % m = q2) (hr : (q2 * a) % m = r) : a ^ e % m = r := by
  rw [← he, pow_succ, mul_comm 2 e', pow_mul, pow_two,
    Nat.mul_mod (a ^ e' * a ^ e'), Nat.mul_mod (a ^ e'), hq, hq2, Nat.mul_mod_mod, hr]

private lemma pow_mod_cast {a a' e e' m m' r r' : ℕ}
    (ha : a = a') (he : e = e') (hm : m = m') (hr : r' = r) (h : a' ^ e' % m' = r') :
    a ^ e % m = r := by
  subst ha; subst he; subst hm; subst hr; exact h

private lemma pow_mod_ne_of_eq {a e m r k : ℕ} (h : a ^ e % m = r) (hne : r ≠ k) :
    a ^ e % m ≠ k := h ▸ hne

private lemma pock_factor_intro {a e n : ℕ} (r u : ℕ)
    (h1 : a ^ e % n = r) (h2 : (u * (r + n - 1)) % n = 1) :
    ∃ r' u' : ℕ, a ^ e % n = r' ∧ (u' * (r' + n - 1)) % n = 1 :=
  ⟨r, u, h1, h2⟩

private lemma natCast_mod_eq_zmod {d p : ℕ} (hd : d ∣ p) (x : ℕ) :
    ((x % p : ℕ) : ZMod d) = (x : ZMod d) :=
  (ZMod.natCast_eq_natCast_iff' (x % p) x d).mpr (Nat.mod_mod_of_dvd x hd)

private lemma zmod_ne_zero_of_mul_mod_one {d p u x : ℕ} [Fact (Nat.Prime d)]
    (hd : d ∣ p) (hux : (u * x) % p = 1) : (x : ZMod d) ≠ 0 := by
  intro hx0
  have h1 : (((u * x) % p : ℕ) : ZMod d) = (1 : ZMod d) := by rw [hux]; simp
  rw [natCast_mod_eq_zmod hd, Nat.cast_mul, hx0, mul_zero] at h1
  exact zero_ne_one h1

private lemma dvd_of_prime_pow_list {d : ℕ} : ∀ (l : List (ℕ × ℕ)),
    (l.map Prod.fst).Nodup →
    (∀ x ∈ l, Nat.Prime x.1 ∧ x.1 ^ x.2 ∣ d) →
    (l.map (fun x => x.1 ^ x.2)).prod ∣ d
  | [], _, _ => one_dvd d
  | (q, e) :: t, hnd, hall => by
    simp only [List.map_cons, List.nodup_cons, List.prod_cons] at hnd ⊢
    have hq := hall (q, e) List.mem_cons_self
    have ht := dvd_of_prime_pow_list t hnd.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hcop_prod : Nat.Coprime (q ^ e) (t.map (fun x => x.1 ^ x.2)).prod := by
      apply Nat.Coprime.pow_left
      have hmem : ∀ y ∈ t.map (fun x => x.1 ^ x.2), Nat.Coprime q y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨⟨q', e'⟩, hmem', rfl⟩
        have hq' := (hall (q', e') (List.mem_cons_of_mem _ hmem')).1
        have hne : q ≠ q' := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(q', e'), hmem', rfl⟩)
        exact ((Nat.coprime_primes hq.1 hq').mpr hne).pow_right e'
      exact Nat.coprime_list_prod_right_iff.mpr hmem
    exact hcop_prod.mul_dvd_of_dvd_of_dvd hq.2 ht

private lemma prime_of_pocklington (n a : ℕ) (facs : List (ℕ × ℕ))
    (hn2 : 2 ≤ n)
    (hF2 : n < (facs.map (fun x => x.1 ^ x.2)).prod * (facs.map (fun x => x.1 ^ x.2)).prod)
    (hFdvd : (n - 1) % (facs.map (fun x => x.1 ^ x.2)).prod = 0)
    (hnd : (facs.map Prod.fst).Nodup)
    (hprimes : ∀ x ∈ facs, Nat.Prime x.1)
    (hfermat : a ^ (n - 1) % n = 1)
    (hfacs : ∀ x ∈ facs, ∃ r u : ℕ, a ^ ((n - 1) / x.1) % n = r ∧ (u * (r + n - 1)) % n = 1) :
    Nat.Prime n := by
  set F := (facs.map (fun x => x.1 ^ x.2)).prod
  have hFdvd' : F ∣ n - 1 := Nat.dvd_of_mod_eq_zero hFdvd
  by_contra hnp
  set p := n.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using this
  have hmod_zmod : ∀ x y : ℕ, x % n = y % n → (x : ZMod p) = (y : ZMod p) := by
    intro x y hxy
    have hx : x % p = (x % n) % p := (Nat.mod_mod_of_dvd x hp_dvd).symm
    have hy : y % p = (y % n) % p := (Nat.mod_mod_of_dvd y hp_dvd).symm
    exact (ZMod.natCast_eq_natCast_iff' x y p).mpr (by rw [hx, hy, hxy])
  have ha_one : ((a : ZMod p)) ^ (n - 1) = 1 := by
    have h1 := hmod_zmod (a ^ (n - 1)) 1 (by rw [hfermat, Nat.mod_eq_of_lt (by omega)])
    simpa using h1
  have ha_nz : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n - 1 ≠ 0)] at ha_one
    exact zero_ne_one ha_one
  set d := orderOf (a : ZMod p)
  have hd_dvd : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha_one
  have hd_dvd_p : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one ha_nz
  have hqe_dvd : ∀ x ∈ facs, Nat.Prime x.1 ∧ x.1 ^ x.2 ∣ d := by
    intro ⟨q, e⟩ hmem
    have hqp : Nat.Prime q := hprimes (q, e) hmem
    refine ⟨hqp, ?_⟩
    have hqe_F : q ^ e ∣ F := List.dvd_prod (List.mem_map.mpr ⟨(q, e), hmem, rfl⟩)
    have hqe_n1 : q ^ e ∣ n - 1 := dvd_trans hqe_F hFdvd'
    rcases hfacs (q, e) hmem with ⟨r, u, hr_eq, hu_inv⟩
    have hr_nz : ((r + n - 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_mul_mod_one hp_dvd hu_inv
    have hnot_one : ((a : ZMod p)) ^ ((n - 1) / q) ≠ 1 := by
      intro h1
      have hr_zmod : (r : ZMod p) = 1 := by
        have := hmod_zmod (a ^ ((n - 1) / q)) r (by
          have hrlt : r < n := by rw [← hr_eq]; exact Nat.mod_lt _ (by omega)
          rw [hr_eq, Nat.mod_eq_of_lt hrlt])
        simpa [h1] using this.symm
      apply hr_nz
      have hcast : ((r + n - 1 : ℕ) : ZMod p) + 1 = (r : ZMod p) + (n : ZMod p) := by
        have : (r + n - 1) + 1 = r + n := by omega
        exact_mod_cast congrArg (Nat.cast (R := ZMod p)) this
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp_dvd
      rw [hr_zmod, hn0, add_zero] at hcast
      linear_combination hcast
    have hnot_dvd : ¬ (d ∣ (n - 1) / q) := by
      intro hdiv
      rcases hdiv with ⟨k, hk⟩
      apply hnot_one
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    rcases hd_dvd with ⟨c, hc⟩
    have hq_not_dvd_c : ¬ (q ∣ c) := by
      intro hqc
      rcases hqc with ⟨c', rfl⟩
      apply hnot_dvd
      refine ⟨c', ?_⟩
      have : n - 1 = q * (d * c') := by rw [hc]; ring
      rw [this, Nat.mul_div_right _ hqp.pos]
    have hcop : Nat.Coprime (q ^ e) c :=
      (hqp.coprime_iff_not_dvd.mpr hq_not_dvd_c).pow_left e
    rw [hc] at hqe_n1
    exact hcop.dvd_of_dvd_mul_right hqe_n1
  have hF_dvd_d : F ∣ d := dvd_of_prime_pow_list facs hnd hqe_dvd
  have hF_dvd_p1 : F ∣ p - 1 := dvd_trans hF_dvd_d hd_dvd_p
  have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
  have hF_le : F ≤ p - 1 := Nat.le_of_dvd hp1_pos hF_dvd_p1
  have hF_lt_p : F < p := by omega
  have hF2_lt : F * F < p * p := Nat.mul_lt_mul'' hF_lt_p hF_lt_p
  omega

/-! ## Pure-`Nat` Projective Doubling & Addition Step Lemmas -/

private def subMod (p a b : ℕ) : ℕ := (a + (p - b % p)) % p

private def projDoubleNat (p b : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  let Y2 := (Y * Y) % p
  let Z2 := (Z * Z) % p
  let bZ2 := (b * Z2) % p
  let t1 := subMod p Y2 ((9 * bZ2) % p)
  let X3 := (((2 * X) % p * Y) % p * t1) % p
  let s1 := (Y2 + 9 * bZ2) % p
  let Y3 := subMod p ((s1 * s1) % p) (((108 * bZ2) % p * bZ2) % p)
  let Z3 := (((8 * Y2) % p * Y) % p * Z) % p
  (X3, Y3, Z3)

private def projAddNat (p : ℕ) (A Q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := A
  let (X2, Y2, Z2) := Q
  let u := subMod p ((Y2 * Z1) % p) ((Y1 * Z2) % p)
  let v := subMod p ((X2 * Z1) % p) ((X1 * Z2) % p)
  let v2 := (v * v) % p
  let v3 := (v2 * v) % p
  let Z1Z2 := (Z1 * Z2) % p
  let X1Z2 := (X1 * Z2) % p
  let u2Z := (((u * u) % p) * Z1Z2) % p
  let w := subMod p (subMod p u2Z v3) (((2 * v2) % p * X1Z2) % p)
  let X3 := (v * w) % p
  let Y3 := subMod p ((u * subMod p ((v2 * X1Z2) % p) w) % p) (((v3 * Y1) % p * Z2) % p)
  let Z3 := (v3 * Z1Z2) % p
  (X3, Y3, Z3)

private def toZModVec (d : ℕ) (P : ℕ × ℕ × ℕ) : Fin 3 → ZMod d :=
  ![(P.1 : ZMod d), (P.2.1 : ZMod d), (P.2.2 : ZMod d)]

private lemma toZModVec_0 (d : ℕ) (P : ℕ × ℕ × ℕ) : toZModVec d P 0 = (P.1 : ZMod d) := rfl
private lemma toZModVec_1 (d : ℕ) (P : ℕ × ℕ × ℕ) : toZModVec d P 1 = (P.2.1 : ZMod d) := rfl
private lemma toZModVec_2 (d : ℕ) (P : ℕ × ℕ × ℕ) : toZModVec d P 2 = (P.2.2 : ZMod d) := rfl

private lemma v3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma v3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma v3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private lemma projPoint_mk_eq {K : Type*} [Field K] {W : WeierstrassCurve.Projective K}
    {p q : WeierstrassCurve.Projective.PointClass K}
    (hp : W.NonsingularLift p) (hq : W.NonsingularLift q) (h : p = q) :
    WeierstrassCurve.Projective.Point.mk hp = WeierstrassCurve.Projective.Point.mk hq := by
  subst h; rfl

private lemma natCast_subMod_eq_zmod {d p : ℕ} (hd : d ∣ p) (hp : 0 < p) (a b : ℕ) :
    ((subMod p a b : ℕ) : ZMod d) = (a : ZMod d) - (b : ZMod d) := by
  simp only [subMod]
  rw [natCast_mod_eq_zmod hd, Nat.cast_add]
  have hle : b % p ≤ p := le_of_lt (Nat.mod_lt b hp)
  rw [Nat.cast_sub hle, (ZMod.natCast_eq_zero_iff p d).mpr hd, natCast_mod_eq_zmod hd]
  ring

private lemma projDoubleNat_cast {d p : ℕ} (hd : d ∣ p) (hp : 0 < p) (b : ℕ) (P : ℕ × ℕ × ℕ) :
    toZModVec d (projDoubleNat p b P) = completeDoubleJ0 (b : ZMod d) (toZModVec d P) := by
  ext i
  fin_cases i
  · change toZModVec d (projDoubleNat p b P) 0 = completeDoubleJ0 (b : ZMod d) (toZModVec d P) 0
    rw [toZModVec_0]; simp only [projDoubleNat, completeDoubleJ0, v3_0, toZModVec_0, toZModVec_1, toZModVec_2,
      natCast_mod_eq_zmod hd, natCast_subMod_eq_zmod hd hp, Nat.cast_mul, Nat.cast_ofNat]; ring
  · change toZModVec d (projDoubleNat p b P) 1 = completeDoubleJ0 (b : ZMod d) (toZModVec d P) 1
    rw [toZModVec_1]; simp only [projDoubleNat, completeDoubleJ0, v3_1, toZModVec_1, toZModVec_2,
      natCast_mod_eq_zmod hd, natCast_subMod_eq_zmod hd hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  · change toZModVec d (projDoubleNat p b P) 2 = completeDoubleJ0 (b : ZMod d) (toZModVec d P) 2
    rw [toZModVec_2]; simp only [projDoubleNat, completeDoubleJ0, v3_2, toZModVec_1, toZModVec_2,
      natCast_mod_eq_zmod hd, Nat.cast_mul, Nat.cast_ofNat]; ring

private lemma projAddNat_sound {d p : ℕ} [Fact (Nat.Prime d)] (hd : d ∣ p) (hp : 0 < p)
    {b : ℕ} (A Q : ℕ × ℕ × ℕ)
    (hA : (shortW (0 : ZMod d) (b : ZMod d)).Nonsingular (toZModVec d A))
    (hQ : (shortW (0 : ZMod d) (b : ZMod d)).Nonsingular (toZModVec d Q))
    (hZA : (A.2.2 : ZMod d) ≠ 0) (hZQ : (Q.2.2 : ZMod d) ≠ 0)
    (hv : (Q.1 : ZMod d) * (A.2.2 : ZMod d) - (A.1 : ZMod d) * (Q.2.2 : ZMod d) ≠ 0) :
    ∃ hR : (shortW (0 : ZMod d) (b : ZMod d)).Nonsingular (toZModVec d (projAddNat p A Q)),
      WeierstrassCurve.Projective.Point.mk
        (show (shortW (0 : ZMod d) (b : ZMod d)).NonsingularLift ⟦toZModVec d (projAddNat p A Q)⟧ from hR) =
      WeierstrassCurve.Projective.Point.mk
        (show (shortW (0 : ZMod d) (b : ZMod d)).NonsingularLift ⟦toZModVec d A⟧ from hA) +
      WeierstrassCurve.Projective.Point.mk
        (show (shortW (0 : ZMod d) (b : ZMod d)).NonsingularLift ⟦toZModVec d Q⟧ from hQ) := by
  classical
  let W := shortW (0 : ZMod d) (b : ZMod d)
  let X1 : ZMod d := A.1; let Y1 : ZMod d := A.2.1; let Z1 : ZMod d := A.2.2
  let X2 : ZMod d := Q.1; let Y2 : ZMod d := Q.2.1; let Z2 : ZMod d := Q.2.2
  let x1 : ZMod d := X1 / Z1; let y1 : ZMod d := Y1 / Z1
  let x2 : ZMod d := X2 / Z2; let y2 : ZMod d := Y2 / Z2
  have hZA' : toZModVec d A 2 ≠ 0 := by simpa [toZModVec] using hZA
  have hZQ' : toZModVec d Q 2 ≠ 0 := by simpa [toZModVec] using hZQ
  have haA : W.toAffine.Nonsingular x1 y1 := by
    have := (WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hZA').mp hA
    simpa [toZModVec, x1, y1, X1, Y1, Z1] using this
  have haQ : W.toAffine.Nonsingular x2 y2 := by
    have := (WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hZQ').mp hQ
    simpa [toZModVec, x2, y2, X2, Y2, Z2] using this
  have hx_ne : x1 ≠ x2 := by
    intro heq
    apply hv
    have : X1 * Z2 = X2 * Z1 := by
      have h1 : X1 / Z1 = X2 / Z2 := heq
      rw [div_eq_div_iff hZA hZQ] at h1; exact h1
    change X2 * Z1 - X1 * Z2 = 0; rw [this, sub_self]
  have hxy_ne : ¬(x1 = x2 ∧ y1 = W.toAffine.negY x2 y2) := fun h => hx_ne h.1
  let l := W.toAffine.slope x1 x2 y1 y2
  let x3 := W.toAffine.addX x1 x2 l
  let y3 := W.toAffine.addY x1 x2 y1 l
  have hns3 : W.toAffine.Nonsingular x3 y3 :=
    WeierstrassCurve.Affine.nonsingular_add haA haQ hxy_ne
  let u : ZMod d := Y2 * Z1 - Y1 * Z2
  let v : ZMod d := X2 * Z1 - X1 * Z2
  let w : ZMod d := u ^ 2 * Z1 * Z2 - v ^ 3 - 2 * v ^ 2 * X1 * Z2
  have hv_nz : v ≠ 0 := hv
  have hZ3_nz : v ^ 3 * Z1 * Z2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hv_nz) hZA) hZQ
  have hl_eq : l = u / v := by
    have h1 : l = (y1 - y2) / (x1 - x2) := by
      simp only [l, WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    rw [h1, div_eq_div_iff (sub_ne_zero.mpr hx_ne) hv_nz]
    have hx_sub : (x1 - x2) * (Z1 * Z2) = -v := by
      simp only [x1, x2, v]
      calc (X1 / Z1 - X2 / Z2) * (Z1 * Z2) = (X1 / Z1 * Z1) * Z2 - (X2 / Z2 * Z2) * Z1 := by ring
        _ = X1 * Z2 - X2 * Z1 := by rw [div_mul_cancel₀ _ hZA, div_mul_cancel₀ _ hZQ]
        _ = -(X2 * Z1 - X1 * Z2) := by ring
    have hy_sub : (y1 - y2) * (Z1 * Z2) = -u := by
      simp only [y1, y2, u]
      calc (Y1 / Z1 - Y2 / Z2) * (Z1 * Z2) = (Y1 / Z1 * Z1) * Z2 - (Y2 / Z2 * Z2) * Z1 := by ring
        _ = Y1 * Z2 - Y2 * Z1 := by rw [div_mul_cancel₀ _ hZA, div_mul_cancel₀ _ hZQ]
        _ = -(Y2 * Z1 - Y1 * Z2) := by ring
    have hZ12 : Z1 * Z2 ≠ 0 := mul_ne_zero hZA hZQ
    apply mul_right_cancel₀ hZ12
    calc (y1 - y2) * v * (Z1 * Z2) = ((y1 - y2) * (Z1 * Z2)) * v := by ring
      _ = (-u) * v := by rw [hy_sub]
      _ = u * (-v) := by ring
      _ = u * ((x1 - x2) * (Z1 * Z2)) := by rw [← hx_sub]
      _ = u * (x1 - x2) * (Z1 * Z2) := by ring
  have hx3_eq : x3 = (v * w) / (v ^ 3 * Z1 * Z2) := by
    have h1 : x3 = l ^ 2 - x1 - x2 := by
      simp only [x3, W, shortW_addX]
    rw [h1, hl_eq, eq_div_iff hZ3_nz]
    have hxv : (x1 + x2) * (Z1 * Z2) = X1 * Z2 + X2 * Z1 := by
      simp only [x1, x2]
      calc (X1 / Z1 + X2 / Z2) * (Z1 * Z2) = (X1 / Z1 * Z1) * Z2 + (X2 / Z2 * Z2) * Z1 := by ring
        _ = X1 * Z2 + X2 * Z1 := by rw [div_mul_cancel₀ _ hZA, div_mul_cancel₀ _ hZQ]
    have hsub : (u / v) ^ 2 * (v ^ 3 * Z1 * Z2) = v * (u ^ 2 * Z1 * Z2) := by
      rw [div_pow]
      have : u ^ 2 / v ^ 2 * (v ^ 3 * Z1 * Z2) = (u ^ 2 / v ^ 2 * v ^ 2) * (v * Z1 * Z2) := by ring
      rw [this, div_mul_cancel₀ _ (pow_ne_zero 2 hv_nz)]; ring
    calc ((u / v) ^ 2 - x1 - x2) * (v ^ 3 * Z1 * Z2)
        = (u / v) ^ 2 * (v ^ 3 * Z1 * Z2) - v ^ 3 * ((x1 + x2) * (Z1 * Z2)) := by ring
      _ = v * (u ^ 2 * Z1 * Z2) - v ^ 3 * (X1 * Z2 + X2 * Z1) := by rw [hsub, hxv]
      _ = v * (u ^ 2 * Z1 * Z2 - v ^ 2 * (X1 * Z2 + X2 * Z1)) := by ring
      _ = v * w := by simp only [w, v]; ring
  have hy3_eq : y3 = (u * (v ^ 2 * X1 * Z2 - w) - v ^ 3 * Y1 * Z2) / (v ^ 3 * Z1 * Z2) := by
    have h1 : y3 = l * (x1 - x3) - y1 := by
      simp only [y3, x3, W, shortW_addY, shortW_addX]
    rw [h1, hl_eq, hx3_eq, eq_div_iff hZ3_nz]
    have ht1 : (u / v) * x1 * (v ^ 3 * Z1 * Z2) = u * (v ^ 2 * X1 * Z2) := by
      simp only [x1]
      calc u / v * (X1 / Z1) * (v ^ 3 * Z1 * Z2)
          = (u / v * v) * (X1 / Z1 * Z1) * (v ^ 2 * Z2) := by ring
        _ = u * X1 * (v ^ 2 * Z2) := by rw [div_mul_cancel₀ _ hv_nz, div_mul_cancel₀ _ hZA]
        _ = u * (v ^ 2 * X1 * Z2) := by ring
    have ht2 : (u / v) * ((v * w) / (v ^ 3 * Z1 * Z2)) * (v ^ 3 * Z1 * Z2) = u * w := by
      calc u / v * (v * w / (v ^ 3 * Z1 * Z2)) * (v ^ 3 * Z1 * Z2)
          = u / v * ((v * w / (v ^ 3 * Z1 * Z2)) * (v ^ 3 * Z1 * Z2)) := by ring
        _ = u / v * (v * w) := by rw [div_mul_cancel₀ _ hZ3_nz]
        _ = (u / v * v) * w := by ring
        _ = u * w := by rw [div_mul_cancel₀ _ hv_nz]
    have ht3 : y1 * (v ^ 3 * Z1 * Z2) = v ^ 3 * Y1 * Z2 := by
      simp only [y1]
      calc Y1 / Z1 * (v ^ 3 * Z1 * Z2) = (Y1 / Z1 * Z1) * (v ^ 3 * Z2) := by ring
        _ = Y1 * (v ^ 3 * Z2) := by rw [div_mul_cancel₀ _ hZA]
        _ = v ^ 3 * Y1 * Z2 := by ring
    calc (u / v * (x1 - v * w / (v ^ 3 * Z1 * Z2)) - y1) * (v ^ 3 * Z1 * Z2)
        = (u / v) * x1 * (v ^ 3 * Z1 * Z2) - (u / v) * ((v * w) / (v ^ 3 * Z1 * Z2)) * (v ^ 3 * Z1 * Z2) -
            y1 * (v ^ 3 * Z1 * Z2) := by ring
      _ = u * (v ^ 2 * X1 * Z2) - u * w - v ^ 3 * Y1 * Z2 := by rw [ht1, ht2, ht3]
      _ = u * (v ^ 2 * X1 * Z2 - w) - v ^ 3 * Y1 * Z2 := by ring
  have hR_cast : toZModVec d (projAddNat p A Q) =
      ![v * w, u * (v ^ 2 * X1 * Z2 - w) - v ^ 3 * Y1 * Z2, v ^ 3 * Z1 * Z2] := by
    ext i; fin_cases i
    · change toZModVec d (projAddNat p A Q) 0 =
        ![v * w, u * (v ^ 2 * X1 * Z2 - w) - v ^ 3 * Y1 * Z2, v ^ 3 * Z1 * Z2] 0
      rw [toZModVec_0, v3_0]; simp only [projAddNat, natCast_mod_eq_zmod hd,
        natCast_subMod_eq_zmod hd hp, Nat.cast_mul, Nat.cast_ofNat, u, v, w, X1, Y1, Z1, X2, Y2, Z2]; ring
    · change toZModVec d (projAddNat p A Q) 1 =
        ![v * w, u * (v ^ 2 * X1 * Z2 - w) - v ^ 3 * Y1 * Z2, v ^ 3 * Z1 * Z2] 1
      rw [toZModVec_1, v3_1]; simp only [projAddNat, natCast_mod_eq_zmod hd,
        natCast_subMod_eq_zmod hd hp, Nat.cast_mul, Nat.cast_ofNat, u, v, w, X1, Y1, Z1, X2, Y2, Z2]; ring
    · change toZModVec d (projAddNat p A Q) 2 =
        ![v * w, u * (v ^ 2 * X1 * Z2 - w) - v ^ 3 * Y1 * Z2, v ^ 3 * Z1 * Z2] 2
      rw [toZModVec_2, v3_2]; simp only [projAddNat, natCast_mod_eq_zmod hd,
        natCast_subMod_eq_zmod hd hp, Nat.cast_mul, v, X1, Z1, X2, Z2]; ring
  have hRZ_nz : toZModVec d (projAddNat p A Q) 2 ≠ 0 := by
    rw [hR_cast]; simpa using hZ3_nz
  have hRX_div : toZModVec d (projAddNat p A Q) 0 / toZModVec d (projAddNat p A Q) 2 = x3 := by
    rw [hR_cast]; simpa using hx3_eq.symm
  have hRY_div : toZModVec d (projAddNat p A Q) 1 / toZModVec d (projAddNat p A Q) 2 = y3 := by
    rw [hR_cast]; simpa using hy3_eq.symm
  have hR_ns : W.Nonsingular (toZModVec d (projAddNat p A Q)) := by
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hRZ_nz, hRX_div, hRY_div]
    exact hns3
  refine ⟨hR_ns, ?_⟩
  apply proj_point_eq_of_toAffine
  rw [map_add]
  have hR_lift : W.NonsingularLift ⟦toZModVec d (projAddNat p A Q)⟧ := hR_ns
  have hA_lift : W.NonsingularLift ⟦toZModVec d A⟧ := hA
  have hQ_lift : W.NonsingularLift ⟦toZModVec d Q⟧ := hQ
  change WeierstrassCurve.Projective.Point.toAffineLift ⟨hR_lift⟩ =
    WeierstrassCurve.Projective.Point.toAffineLift ⟨hA_lift⟩ +
    WeierstrassCurve.Projective.Point.toAffineLift ⟨hQ_lift⟩
  rw [proj_toAffine_mk_some hR_lift hRZ_nz, proj_toAffine_mk_some hA_lift hZA', proj_toAffine_mk_some hQ_lift hZQ']
  rw [WeierstrassCurve.Affine.Point.add_def]
  have hxy_ne' : ¬(toZModVec d A 0 / toZModVec d A 2 = toZModVec d Q 0 / toZModVec d Q 2 ∧
      toZModVec d A 1 / toZModVec d A 2 = W.toAffine.negY (toZModVec d Q 0 / toZModVec d Q 2) (toZModVec d Q 1 / toZModVec d Q 2)) := by
    simpa [toZModVec_0, toZModVec_1, toZModVec_2, x1, y1, x2, y2, X1, Y1, Z1, X2, Y2, Z2] using hxy_ne
  simp only [WeierstrassCurve.Affine.Point.add, hxy_ne', ↓reduceDIte]
  rw [affine_some_eq_iff]
  exact ⟨hRX_div, hRY_div⟩

private def ProjRep (d b : ℕ) [Fact (Nat.Prime d)] (P : ℕ × ℕ × ℕ) (n : ℕ)
    (Gpt : (shortW (0 : ZMod d) (b : ZMod d)).Point) : Prop :=
  ∃ h : (shortW (0 : ZMod d) (b : ZMod d)).Nonsingular (toZModVec d P),
    WeierstrassCurve.Projective.Point.mk
      (show (shortW (0 : ZMod d) (b : ZMod d)).NonsingularLift ⟦toZModVec d P⟧ from h) = n • Gpt

private lemma proj_step_dbl {d p b : ℕ} [Fact (Nat.Prime d)] (hd : d ∣ p) (hp : 0 < p)
    (h2 : (2 : ZMod d) ≠ 0) (h3 : (3 : ZMod d) ≠ 0) (hb : (b : ZMod d) ≠ 0)
    (Gpt : (shortW (0 : ZMod d) (b : ZMod d)).Point)
    (P Q : ℕ × ℕ × ℕ) (n n2 : ℕ)
    (hn : 2 * n = n2) (hPQ : projDoubleNat p b P = Q)
    (hP : ProjRep d b P n Gpt) : ProjRep d b Q n2 Gpt := by
  rcases hP with ⟨hPns, hPeq⟩
  have hD_comp := completeDoubleJ0_complete h2 h3 (b : ZMod d) hb (toZModVec d P) hPns
  have hD_cast := projDoubleNat_cast hd hp b P
  rcases hD_comp.2 with ⟨hDlift, hDeq⟩
  have hQ_ns : (shortW (0 : ZMod d) (b : ZMod d)).Nonsingular (toZModVec d Q) := by
    rw [← hPQ, hD_cast]; exact hDlift
  refine ⟨hQ_ns, ?_⟩
  have hQ_eq : WeierstrassCurve.Projective.Point.mk
      (show (shortW (0 : ZMod d) (b : ZMod d)).NonsingularLift ⟦toZModVec d Q⟧ from hQ_ns) =
      2 • (n • Gpt) := by
    rw [← hPeq]
    subst hPQ
    simpa [hD_cast] using hDeq
  rw [hQ_eq, ← mul_nsmul, mul_comm, hn]

private lemma proj_step_add {d p b : ℕ} [Fact (Nat.Prime d)] (hd : d ∣ p) (hp : 0 < p)
    (Gpt : (shortW (0 : ZMod d) (b : ZMod d)).Point)
    (A Q R : ℕ × ℕ × ℕ) (n1 n2 n3 u : ℕ)
    (hn : n1 + n2 = n3) (hR : projAddNat p A Q = R)
    (hu : (u * ((((A.2.2 * Q.2.2) % p) * subMod p ((Q.1 * A.2.2) % p) ((A.1 * Q.2.2) % p)) % p)) % p = 1)
    (hA : ProjRep d b A n1 Gpt) (hQ : ProjRep d b Q n2 Gpt) : ProjRep d b R n3 Gpt := by
  rcases hA with ⟨hAns, hAeq⟩
  rcases hQ with ⟨hQns, hQeq⟩
  have hprod_nz := zmod_ne_zero_of_mul_mod_one hd hu
  rw [natCast_mod_eq_zmod hd, Nat.cast_mul, natCast_mod_eq_zmod hd, Nat.cast_mul] at hprod_nz
  have hZA : (A.2.2 : ZMod d) ≠ 0 := fun h0 => hprod_nz (by simp [h0])
  have hZQ : (Q.2.2 : ZMod d) ≠ 0 := fun h0 => hprod_nz (by simp [h0])
  have hv_nz : (subMod p ((Q.1 * A.2.2) % p) ((A.1 * Q.2.2) % p) : ZMod d) ≠ 0 :=
    fun h0 => hprod_nz (by simp [h0])
  have hv_sub : (Q.1 : ZMod d) * (A.2.2 : ZMod d) - (A.1 : ZMod d) * (Q.2.2 : ZMod d) ≠ 0 := by
    rw [natCast_subMod_eq_zmod hd hp, natCast_mod_eq_zmod hd, natCast_mod_eq_zmod hd,
      Nat.cast_mul, Nat.cast_mul] at hv_nz
    exact hv_nz
  rcases projAddNat_sound hd hp A Q hAns hQns hZA hZQ hv_sub with ⟨hAdd_ns, hAdd_eq⟩
  subst hR
  refine ⟨hAdd_ns, ?_⟩
  rw [hAdd_eq, hAeq, hQeq, ← add_nsmul, hn]

private lemma secp_glv_cert_intro {d : ℕ} [Fact (Nat.Prime d)]
    (Gpt : (shortW (0 : ZMod d) ((7 : ℕ) : ZMod d)).Point)
    (P1 P2 : ℕ × ℕ × ℕ) (uZ : ℕ)
    (h1 : ProjRep d 7 P1 secp256k1_a1.toNat Gpt)
    (h2 : ProjRep d 7 P2 secp256k1_mb1.toNat Gpt)
    (hZ : (uZ * ((P1.2.2 * P2.2.2) % secp256k1_p)) % secp256k1_p = 1)
    (hX : (P1.1 * P2.2.2) % secp256k1_p = (secp256k1_beta * P2.1 * P1.2.2) % secp256k1_p)
    (hY : (P1.2.1 * P2.2.2) % secp256k1_p = (P2.2.1 * P1.2.2) % secp256k1_p) :
    ∃ (P1' P2' : ℕ × ℕ × ℕ) (uZ' : ℕ),
      ProjRep d 7 P1' secp256k1_a1.toNat Gpt ∧
      ProjRep d 7 P2' secp256k1_mb1.toNat Gpt ∧
      (uZ' * ((P1'.2.2 * P2'.2.2) % secp256k1_p)) % secp256k1_p = 1 ∧
      (P1'.1 * P2'.2.2) % secp256k1_p = (secp256k1_beta * P2'.1 * P1'.2.2) % secp256k1_p ∧
      (P1'.2.1 * P2'.2.2) % secp256k1_p = (P2'.2.1 * P1'.2.2) % secp256k1_p :=
  ⟨P1, P2, uZ, h1, h2, hZ, hX, hY⟩

/-! ## Elaboration-Time Linear-Depth Kernel Proof Term Builders -/

meta section
open Lean Meta Elab Tactic

private partial def egcd (a b : Int) : Int × Int × Int :=
  if b == 0 then (a, 1, 0)
  else
    let (g, x, y) := egcd b (a % b)
    (g, y, x - (a / b) * y)

private def modInvNat (a m : ℕ) : ℕ :=
  let (_, x, _) := egcd (Int.ofNat (a % m)) (Int.ofNat m)
  let r := x % Int.ofNat m
  if r < 0 then (r + Int.ofNat m).toNat else r.toNat

private partial def mkPowModProof (a e m : ℕ) : MetaM (ℕ × Expr) := do
  let aE := mkNatLit a
  let mE := mkNatLit m
  if e == 0 then
    let r := 1 % m
    return (r, mkApp2 (mkConst ``pow_mod_zero) aE mE)
  else
    let e' := e / 2
    let (q, hq) ← mkPowModProof a e' m
    let eE := mkNatLit e
    let qE := mkNatLit q
    let q2 := (q * q) % m
    let q2E := mkNatLit q2
    let he := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) eE
    let hq2 := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) q2E
    if e % 2 == 0 then
      let prf := mkAppN (mkConst ``pow_mod_even) #[aE, mkNatLit e', eE, mE, qE, q2E, he, hq, hq2]
      return (q2, prf)
    else
      let r := (q2 * a) % m
      let rE := mkNatLit r
      let hr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE
      let prf := mkAppN (mkConst ``pow_mod_odd) #[aE, mkNatLit e', eE, mE, qE, q2E, rE, he, hq, hq2, hr]
      return (r, prf)

private def mkNatTriple (P : ℕ × ℕ × ℕ) : Expr :=
  let natTy := mkConst ``Nat
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy natTy
  let p2 := mkApp4 (mkConst ``Prod.mk [0, 0]) natTy natTy (mkNatLit P.2.1) (mkNatLit P.2.2)
  mkApp4 (mkConst ``Prod.mk [0, 0]) natTy pairTy (mkNatLit P.1) p2

private def tripleTy : Expr :=
  let natTy := mkConst ``Nat
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy natTy
  mkApp2 (mkConst ``Prod [0, 0]) natTy pairTy

private def evalSubMod (p a b : ℕ) : ℕ := (a + (p - b % p)) % p

private def evalProjDouble (p b : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  let Y2 := (Y * Y) % p
  let Z2 := (Z * Z) % p
  let bZ2 := (b * Z2) % p
  let t1 := evalSubMod p Y2 ((9 * bZ2) % p)
  let X3 := (((2 * X) % p * Y) % p * t1) % p
  let s1 := (Y2 + 9 * bZ2) % p
  let Y3 := evalSubMod p ((s1 * s1) % p) (((108 * bZ2) % p * bZ2) % p)
  let Z3 := (((8 * Y2) % p * Y) % p * Z) % p
  (X3, Y3, Z3)

private def evalProjAdd (p : ℕ) (A Q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := A
  let (X2, Y2, Z2) := Q
  let u := evalSubMod p ((Y2 * Z1) % p) ((Y1 * Z2) % p)
  let v := evalSubMod p ((X2 * Z1) % p) ((X1 * Z2) % p)
  let v2 := (v * v) % p
  let v3 := (v2 * v) % p
  let Z1Z2 := (Z1 * Z2) % p
  let X1Z2 := (X1 * Z2) % p
  let u2Z := (((u * u) % p) * Z1Z2) % p
  let w := evalSubMod p (evalSubMod p u2Z v3) (((2 * v2) % p * X1Z2) % p)
  let X3 := (v * w) % p
  let Y3 := evalSubMod p ((u * evalSubMod p ((v2 * X1Z2) % p) w) % p) (((v3 * Y1) % p * Z2) % p)
  let Z3 := (v3 * Z1Z2) % p
  (X3, Y3, Z3)

private partial def mkProjSmulProof (dE pE bE instFact hdE hpE h2E h3E hbE GptE hGE : Expr)
    (p b : ℕ) (G : ℕ × ℕ × ℕ) (n : ℕ) : MetaM ((ℕ × ℕ × ℕ) × Expr) := do
  if n == 1 then
    return (G, hGE)
  else
    let n' := n / 2
    let (P, hP) ← mkProjSmulProof dE pE bE instFact hdE hpE h2E h3E hbE GptE hGE p b G n'
    let P2 := evalProjDouble p b P
    let n2 := 2 * n'
    let P2E := mkNatTriple P2
    let hPQ := mkApp2 (mkConst ``Eq.refl [1]) tripleTy P2E
    let hn2 := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n2)
    let hP2 := mkAppN (mkConst ``proj_step_dbl)
      #[dE, pE, bE, instFact, hdE, hpE, h2E, h3E, hbE, GptE,
        mkNatTriple P, P2E, mkNatLit n', mkNatLit n2, hn2, hPQ, hP]
    if n % 2 == 0 then
      return (P2, hP2)
    else
      let P3 := evalProjAdd p P2 G
      let v := evalSubMod p ((G.1 * P2.2.2) % p) ((P2.1 * G.2.2) % p)
      let den := (((P2.2.2 * G.2.2) % p) * v) % p
      let u := modInvNat den p
      let P3E := mkNatTriple P3
      let hR := mkApp2 (mkConst ``Eq.refl [1]) tripleTy P3E
      let hn3 := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n)
      let hu := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
      let hP3 := mkAppN (mkConst ``proj_step_add)
        #[dE, pE, bE, instFact, hdE, hpE, GptE,
          P2E, mkNatTriple G, P3E, mkNatLit n2, mkNatLit 1, mkNatLit n, mkNatLit u,
          hn3, hR, hu, hP2, hGE]
      return (P3, hP3)

end

open Lean Meta Elab Tactic in
local elab "prove_pow_mod" : tactic => do
  let goal ← getMainTarget
  let some (_, lhs, rhs) := goal.eq? | throwError "expected equality"
  let lhsArgs := lhs.getAppArgs
  let powE := lhsArgs[4]!
  let mE := lhsArgs[5]!
  let powArgs := powE.getAppArgs
  let aE := powArgs[4]!
  let eE := powArgs[5]!
  let some a ← (Meta.evalNat (← whnf aE)).run | throwError "a not nat"
  let some e ← (Meta.evalNat (← whnf eE)).run | throwError "e not nat"
  let some m ← (Meta.evalNat (← whnf mE)).run | throwError "m not nat"
  let (r, prf0) ← mkPowModProof a e m
  let rE := mkNatLit r
  let ha := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit a)
  let he := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit e)
  let hm := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit m)
  let hr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE
  let prf := mkAppN (mkConst ``pow_mod_cast)
    #[aE, mkNatLit a, eE, mkNatLit e, mE, mkNatLit m, rhs, rE, ha, he, hm, hr, prf0]
  closeMainGoal `prove_pow_mod prf

open Lean Meta Elab Tactic in
local elab "prove_pow_mod_ne_one" : tactic => do
  let goal ← getMainTarget
  let some (_, lhs, rhs) := goal.ne? | throwError "expected disequality"
  let lhsArgs := lhs.getAppArgs
  let powE := lhsArgs[4]!
  let mE := lhsArgs[5]!
  let powArgs := powE.getAppArgs
  let aE := powArgs[4]!
  let eE := powArgs[5]!
  let some a ← (Meta.evalNat (← whnf aE)).run | throwError "a not nat"
  let some e ← (Meta.evalNat (← whnf eE)).run | throwError "e not nat"
  let some m ← (Meta.evalNat (← whnf mE)).run | throwError "m not nat"
  let some k ← (Meta.evalNat (← whnf rhs)).run | throwError "rhs not nat"
  let (r, prf0) ← mkPowModProof a e m
  if r == k then throwError "unexpectedly equal to {k}"
  let rE := mkNatLit r
  let ha := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit a)
  let he := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit e)
  let hm := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit m)
  let hr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE
  let heq := mkAppN (mkConst ``pow_mod_cast)
    #[aE, mkNatLit a, eE, mkNatLit e, mE, mkNatLit m, rE, rE, ha, he, hm, hr, prf0]
  let hne ← mkDecideProof (← mkAppM ``Ne #[rE, rhs])
  let prf := mkAppN (mkConst ``pow_mod_ne_of_eq) #[aE, eE, mE, rE, rhs, heq, hne]
  closeMainGoal `prove_pow_mod_ne_one prf

open Lean Meta Elab Tactic in
local elab "prove_pock_factor" : tactic => do
  -- Goal: ∃ r u : ℕ, a ^ ((n - 1) / q) % n = r ∧ (u * (r + n - 1)) % n = 1
  let goal ← getMainTarget
  let some (_, body1) := goal.app2? ``Exists | throwError "expected Exists r"
  let body1 := body1.bindingBody!
  let some (_, body2) := body1.app2? ``Exists | throwError "expected Exists u"
  let conj := body2.bindingBody!
  let some (leftConj, _) := conj.and? | throwError "expected And"
  let some (_, lhs, _) := leftConj.eq? | throwError "expected eq"
  let lhsArgs := lhs.getAppArgs
  let powE := lhsArgs[4]!
  let mE := lhsArgs[5]!
  let powArgs := powE.getAppArgs
  let aE := powArgs[4]!
  let eE := powArgs[5]!
  let some a ← (Meta.evalNat (← whnf aE)).run | throwError "a not nat"
  let some e ← (Meta.evalNat (← whnf eE)).run | throwError "e not nat"
  let some n ← (Meta.evalNat (← whnf mE)).run | throwError "n not nat"
  let (r, prf0) ← mkPowModProof a e n
  let u := modInvNat (r + n - 1) n
  let rE := mkNatLit r
  let uE := mkNatLit u
  let ha := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit a)
  let he := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit e)
  let hm := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n)
  let hr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE
  let hpow := mkAppN (mkConst ``pow_mod_cast)
    #[aE, mkNatLit a, eE, mkNatLit e, mE, mkNatLit n, rE, rE, ha, he, hm, hr, prf0]
  let hinv := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
  let prf := mkAppN (mkConst ``pock_factor_intro) #[aE, eE, mE, rE, uE, hpow, hinv]
  closeMainGoal `prove_pock_factor prf

open Lean Meta Elab Tactic in
local elab "prove_secp_glv_cert" dTerm:ident instTerm:ident hdTerm:ident hpTerm:ident h2Term:ident h3Term:ident hbTerm:ident GptTerm:ident hGTerm:ident : tactic => do
  let dE ← elabTerm dTerm none
  let instFact ← elabTerm instTerm none
  let hdE ← elabTerm hdTerm none
  let hpE ← elabTerm hpTerm none
  let h2E ← elabTerm h2Term none
  let h3E ← elabTerm h3Term none
  let hbE ← elabTerm hbTerm none
  let GptE ← elabTerm GptTerm none
  let hGE ← elabTerm hGTerm none
  let pE := mkConst ``secp256k1_p
  let bE := mkNatLit 7
  let p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
  let G : ℕ × ℕ × ℕ :=
    (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8, 1)
  let a1n : ℕ := 0x3086d221a7d46bcde86c90e49284eb15
  let mb1n : ℕ := 0xe4437ed6010e88286f547fa90abfe4c3
  let (P1, hP1) ← mkProjSmulProof dE pE bE instFact hdE hpE h2E h3E hbE GptE hGE p 7 G a1n
  let (P2, hP2) ← mkProjSmulProof dE pE bE instFact hdE hpE h2E h3E hbE GptE hGE p 7 G mb1n
  let uZ := modInvNat ((P1.2.2 * P2.2.2) % p) p
  let hZ := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
  let hX := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit ((P1.1 * P2.2.2) % p))
  let hY := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit ((P1.2.1 * P2.2.2) % p))
  let prf := mkAppN (mkConst ``secp_glv_cert_intro)
    #[dE, instFact, GptE, mkNatTriple P1, mkNatTriple P2, mkNatLit uZ, hP1, hP2, hZ, hX, hY]
  closeMainGoal `prove_secp_glv_cert prf

/-! ## Machine-Checked Pocklington Proofs for `secp256k1_r` and `bls12_381_r` -/

private lemma prime_2861 : Nat.Prime 2861 :=
  prime_of_pocklington 2861 2 [(2, 2), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_4051 : Nat.Prime 4051 :=
  prime_of_pocklington 4051 3 [(2, 1), (3, 4)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_16699 : Nat.Prime 16699 :=
  prime_of_pocklington 16699 3 [(2, 1), (3, 1), (11, 2)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_85831 : Nat.Prime 85831 :=
  prime_of_pocklington 85831 3 [(2, 1), (3, 1), (5, 1), (2861, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · decide
        · exact prime_2861)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_120233 : Nat.Prime 120233 :=
  prime_of_pocklington 120233 3 [(2, 3), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_q1_secp : Nat.Prime 107361793816595537 :=
  prime_of_pocklington 107361793816595537 3 [(2, 4), (16699, 1), (85831, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · exact prime_16699
        · exact prime_85831)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_q2_secp : Nat.Prime 174723607534414371449 :=
  prime_of_pocklington 174723607534414371449 3 [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · decide
        · exact prime_4051
        · exact prime_120233)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_631 : Nat.Prime 631 :=
  prime_of_pocklington 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_523 : Nat.Prime 523 :=
  prime_of_pocklington 523 2 [(2, 1), (3, 2), (29, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_secp256k1_r : Nat.Prime secp256k1_r :=
  prime_of_pocklington secp256k1_r 7
    [(2, 6), (3, 1), (149, 1), (631, 1), (107361793816595537, 1), (174723607534414371449, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · decide
        · exact prime_631
        · exact prime_q1_secp
        · exact prime_q2_secp)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_1607 : Nat.Prime 1607 :=
  prime_of_pocklington 1607 5 [(2, 1), (11, 1), (73, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_10177 : Nat.Prime 10177 :=
  prime_of_pocklington 10177 7 [(2, 6), (3, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_20921 : Nat.Prime 20921 :=
  prime_of_pocklington 20921 3 [(2, 3), (5, 1), (523, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · exact prime_523)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_47737 : Nat.Prime 47737 :=
  prime_of_pocklington 47737 5 [(2, 3), (3, 3), (13, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_125527 : Nat.Prime 125527 :=
  prime_of_pocklington 125527 5 [(2, 1), (3, 1), (20921, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · exact prime_20921)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_859267 : Nat.Prime 859267 :=
  prime_of_pocklington 859267 2 [(2, 1), (3, 2), (47737, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · exact prime_47737)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_906349 : Nat.Prime 906349 :=
  prime_of_pocklington 906349 2 [(2, 2), (3, 1), (47, 1), (1607, 1)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · decide
        · exact prime_1607)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> prove_pock_factor)

private lemma prime_bls12_381_r : Nat.Prime bls12_381_r :=
  prime_of_pocklington bls12_381_r 7
    [(2, 32), (3, 1), (11, 1), (19, 1), (10177, 1), (125527, 1), (859267, 1), (906349, 2)]
    (by decide) (by decide) (by decide) (by decide)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · decide
        · decide
        · exact prime_10177
        · exact prime_125527
        · exact prime_859267
        · exact prime_906349)
    (by prove_pow_mod)
    (by rintro ⟨q, e⟩ h; simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          prove_pock_factor)

/-! ## Elementary Cardinality Bound `|E_b(ZMod d)| ≤ 2d + 1` -/

private lemma card_shortW_le_two_mul_add_one {d : ℕ} [Fact (Nat.Prime d)]
    (h2 : (2 : ZMod d) ≠ 0) (b : ZMod d) :
    ∃ (_ : Fintype (shortW (0 : ZMod d) b).Point),
      Fintype.card (shortW (0 : ZMod d) b).Point ≤ 2 * d + 1 := by
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortW (0 : ZMod d) b)
  let f : (shortW (0 : ZMod d) b).toAffine.Point → Option (ZMod d × Bool) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have hf_inj : Function.Injective f := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => simp [f] at hPQ
    | some x1 y1 h1 =>
      cases Q with
      | zero => simp [f] at hPQ
      | some x2 y2 h2' =>
        simp only [f, Option.some.injEq, Prod.mk.injEq] at hPQ
        rcases hPQ with ⟨rfl, hbit⟩
        have heq1 : y1 ^ 2 = x1 ^ 3 + b := by
          have := h1.left
          simp only [shortW, WeierstrassCurve.Affine.equation_iff] at this
          linear_combination this
        have heq2 : y2 ^ 2 = x1 ^ 3 + b := by
          have := h2'.left
          simp only [shortW, WeierstrassCurve.Affine.equation_iff] at this
          linear_combination this
        have hysq : y1 ^ 2 = y2 ^ 2 := heq1.trans heq2.symm
        have hy_eq : y1 = y2 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with h | h
          · exact h
          · by_cases hy2_0 : y2 = 0
            · rw [hy2_0, neg_zero] at h; exact h.trans hy2_0.symm
            · exfalso
              have hne : y2 ≠ -y2 := by
                intro heq
                have : (2 : ZMod d) * y2 = 0 := by linear_combination heq
                exact hy2_0 ((mul_eq_zero.mp this).resolve_left h2)
              have hval_ne : y2.val ≠ (-y2).val := fun hv => hne (ZMod.val_injective d hv)
              rw [h, neg_neg] at hbit
              by_cases hlt : y2.val ≤ (-y2).val
              · have hgt : ¬ ((-y2).val ≤ y2.val) := by omega
                simp [hlt, hgt] at hbit
              · have hgt : (-y2).val ≤ y2.val := by omega
                simp [hlt, hgt] at hbit
        subst hy_eq; rfl
  have hcomp_inj : Function.Injective (f ∘ e) := hf_inj.comp e.injective
  have : Finite (shortW (0 : ZMod d) b).Point := Finite.of_injective (f ∘ e) hcomp_inj
  let instF : Fintype (shortW (0 : ZMod d) b).Point := Fintype.ofFinite _
  refine ⟨instF, ?_⟩
  have hle := Fintype.card_le_of_injective (f ∘ e) hcomp_inj
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm] using hle

/-! ## One-Step GLV-ECPP Verification on `secp256k1` -/

private def secp256k1_u42 : ℕ :=
  0xf9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e78edb6d7b4

private lemma secp256k1_a1_mb1_glv_eq {d : ℕ} [instF : Fact (Nat.Prime d)]
    (hd : d ∣ secp256k1_p) (hp : 0 < secp256k1_p)
    (h2 : (2 : ZMod d) ≠ 0) (h3 : (3 : ZMod d) ≠ 0) (h7 : ((7 : ℕ) : ZMod d) ≠ 0)
    (Gpt : (shortW (0 : ZMod d) ((7 : ℕ) : ZMod d)).Point)
    (hG : ProjRep d 7 (secp256k1_Gx, secp256k1_Gy, 1) 1 Gpt) :
    ∃ (P1 P2 : ℕ × ℕ × ℕ) (uZ : ℕ),
      ProjRep d 7 P1 secp256k1_a1.toNat Gpt ∧
      ProjRep d 7 P2 secp256k1_mb1.toNat Gpt ∧
      (uZ * ((P1.2.2 * P2.2.2) % secp256k1_p)) % secp256k1_p = 1 ∧
      (P1.1 * P2.2.2) % secp256k1_p = (secp256k1_beta * P2.1 * P1.2.2) % secp256k1_p ∧
      (P1.2.1 * P2.2.2) % secp256k1_p = (P2.2.1 * P1.2.2) % secp256k1_p := by
  prove_secp_glv_cert d instF hd hp h2 h3 h7 Gpt hG

private lemma glv_extract_lam {G : Type*} [AddCommGroup G] (ω : G → G)
    (hω_add : ∀ P Q, ω (P + Q) = ω P + ω Q)
    (hω_sum : ∀ P, P + ω P + ω (ω P) = 0)
    {r a1 mb1 lam u : ℕ} {P : G}
    (ha1_eq : a1 • P = mb1 • ω P)
    (hr_eq : r = mb1 * mb1 + mb1 * a1 + a1 * a1)
    (hu1 : (u * mb1) % r = 1) (hu2 : (u * a1) % r = lam) :
    r • P = 0 ∧ ω P = lam • P := by
  have hω_zero : ω 0 = 0 := by
    have h := hω_add 0 0; rw [add_zero] at h
    exact add_left_cancel (a := ω 0) (by simpa using h)
  have hω_nsmul : ∀ (n : ℕ) (Q : G), ω (n • Q) = n • ω Q := by
    intro n Q
    induction n with
    | zero => simpa using hω_zero
    | succ k ih => rw [succ_nsmul, succ_nsmul, hω_add, ih]
  have hstep_w2 : (a1 * a1) • P = (mb1 * mb1) • ω (ω P) := by
    calc (a1 * a1) • P = a1 • (a1 • P) := by rw [mul_nsmul]
      _ = a1 • (mb1 • ω P) := by rw [ha1_eq]
      _ = mb1 • (a1 • ω P) := by rw [← mul_nsmul, mul_comm, mul_nsmul]
      _ = mb1 • ω (a1 • P) := by rw [hω_nsmul]
      _ = mb1 • ω (mb1 • ω P) := by rw [ha1_eq]
      _ = (mb1 * mb1) • ω (ω P) := by rw [hω_nsmul, ← mul_nsmul]
  have hr_zero : r • P = 0 := by
    have hsum := congrArg (fun Q => (mb1 * mb1) • Q) (hω_sum P)
    simp only [smul_add, smul_zero] at hsum
    have hmid : (mb1 * mb1) • ω P = (mb1 * a1) • P := by
      rw [mul_nsmul, ← ha1_eq, ← mul_nsmul, mul_comm]
    rw [hmid, ← hstep_w2, ← add_nsmul, ← add_nsmul, ← hr_eq] at hsum
    exact hsum
  have hmod_smul : ∀ (k : ℕ) (Q : G), r • Q = 0 → k • Q = (k % r) • Q := by
    intro k Q hQ0
    conv_lhs => rw [← Nat.div_add_mod k r]
    rw [add_nsmul, mul_nsmul, hQ0, nsmul_zero, zero_add]
  have hr_wP_zero : r • ω P = 0 := by rw [← hω_nsmul, hr_zero, hω_zero]
  have hwP_eq_lam : ω P = lam • P := by
    have hmul := congrArg (fun Q => u • Q) ha1_eq
    rw [← mul_nsmul, mul_comm a1 u, ← mul_nsmul, mul_comm mb1 u] at hmul
    rw [hmod_smul (u * a1) P hr_zero, hmod_smul (u * mb1) (ω P) hr_wP_zero,
      hu1, hu2, one_nsmul] at hmul
    exact hmul.symm
  exact ⟨hr_zero, hwP_eq_lam⟩

private lemma secp256k1_glv_rel_mod_prime {d : ℕ} [Fact (Nat.Prime d)]
    (hd : d ∣ secp256k1_p) :
    ∃ (hG : (shortW (0 : ZMod d) 7).NonsingularLift
        ⟦![(secp256k1_Gx : ZMod d), (secp256k1_Gy : ZMod d), 1]⟧)
      (hwG : (shortW (0 : ZMod d) 7).NonsingularLift
        ⟦![(secp256k1_beta : ZMod d) * (secp256k1_Gx : ZMod d), (secp256k1_Gy : ZMod d), 1]⟧),
      (secp256k1_r • WeierstrassCurve.Projective.Point.mk hG = 0) ∧
      (WeierstrassCurve.Projective.Point.mk hG ≠ 0) ∧
      (WeierstrassCurve.Projective.Point.mk hwG =
        secp256k1_lam • WeierstrassCurve.Projective.Point.mk hG) ∧
      ((2 : ZMod d) ≠ 0) := by
  have hp_pos : 0 < secp256k1_p := by decide
  have h42_nz : (42 : ZMod d) ≠ 0 :=
    zmod_ne_zero_of_mul_mod_one (u := secp256k1_u42) hd (by decide)
  have h2 : (2 : ZMod d) ≠ 0 := fun h0 => h42_nz (by
    have : (42 : ZMod d) = 2 * 21 := by norm_num
    rw [this, h0, zero_mul])
  have h3 : (3 : ZMod d) ≠ 0 := fun h0 => h42_nz (by
    have : (42 : ZMod d) = 3 * 14 := by norm_num
    rw [this, h0, zero_mul])
  have h7 : (7 : ZMod d) ≠ 0 := fun h0 => h42_nz (by
    have : (42 : ZMod d) = 7 * 6 := by norm_num
    rw [this, h0, zero_mul])
  have hβ : (secp256k1_beta : ZMod d) ^ 2 + (secp256k1_beta : ZMod d) + 1 = 0 := by
    have h0 : (((secp256k1_beta ^ 2 + secp256k1_beta + 1) % secp256k1_p : ℕ) : ZMod d) = 0 := by
      rw [show (secp256k1_beta ^ 2 + secp256k1_beta + 1) % secp256k1_p = 0 by decide]; simp
    rw [natCast_mod_eq_zmod hd] at h0
    push_cast at h0; exact h0
  have hG_eq : (secp256k1_Gy : ZMod d) ^ 2 = (secp256k1_Gx : ZMod d) ^ 3 + 7 := by
    have h1 : (((secp256k1_Gy ^ 2) % secp256k1_p : ℕ) : ZMod d) =
        (((secp256k1_Gx ^ 3 + 7) % secp256k1_p : ℕ) : ZMod d) := by
      rw [show (secp256k1_Gy ^ 2) % secp256k1_p = (secp256k1_Gx ^ 3 + 7) % secp256k1_p by decide]
    rw [natCast_mod_eq_zmod hd, natCast_mod_eq_zmod hd] at h1
    push_cast at h1; exact h1
  let Gvec : Fin 3 → ZMod d := ![(secp256k1_Gx : ZMod d), (secp256k1_Gy : ZMod d), 1]
  have hG_ns : (shortW (0 : ZMod d) 7).Nonsingular Gvec := by
    apply shortW_nonsingular_of_eq h2 h3
    · have : (4 : ZMod d) * 0 ^ 3 + 27 * (7 : ZMod d) ^ 2 = 3 * 3 * 3 * 7 * 7 := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h3) h3) h7) h7
    · rw [WeierstrassCurve.Projective.equation_iff]
      simp [Gvec]; linear_combination hG_eq
    · right; right; simp [Gvec]
  let Gpt := WeierstrassCurve.Projective.Point.mk
    (show (shortW (0 : ZMod d) 7).NonsingularLift ⟦Gvec⟧ from hG_ns)
  have hG_vec_eq : toZModVec d (secp256k1_Gx, secp256k1_Gy, 1) = Gvec := by
    ext i; fin_cases i <;> simp [toZModVec, Gvec]
  have hG_rep : ProjRep d 7 (secp256k1_Gx, secp256k1_Gy, 1) 1 (by simpa using Gpt) := by
    refine ⟨by simpa [hG_vec_eq] using hG_ns, ?_⟩
    simp [hG_vec_eq, Gpt]
  rcases secp256k1_a1_mb1_glv_eq hd hp_pos h2 h3 (by simpa using h7) (by simpa using Gpt) hG_rep with
    ⟨P1, P2, uZ, ⟨hP1, hP1eq⟩, ⟨hP2, hP2eq⟩, huZ, hXrel, hYrel⟩
  rcases complete_tau_map_and_horner_eval_proof h2 h3 (7 : ZMod d) (secp256k1_beta : ZMod d) h7 hβ with
    ⟨ω, _, hω_map, hω_alg, _⟩
  have hω_add : ∀ P Q, ω (P + Q) = ω P + ω Q := fun P Q => (hω_alg P Q).1
  have hω_sum : ∀ P, P + ω P + ω (ω P) = 0 := fun P => (hω_alg P P).2.2.1
  have hω_zero : ω 0 = 0 := by
    have h := hω_add 0 0; rw [add_zero] at h
    exact add_left_cancel (a := ω 0) (by simpa using h)
  have hω_nsmul : ∀ (n : ℕ) (P : (shortW (0 : ZMod d) 7).Point), ω (n • P) = n • ω P := by
    intro n P
    induction n with
    | zero => simpa using hω_zero
    | succ k ih => rw [succ_nsmul, succ_nsmul, hω_add, ih]
  have hZ12_nz : (((P1.2.2 * P2.2.2) % secp256k1_p : ℕ) : ZMod d) ≠ 0 :=
    zmod_ne_zero_of_mul_mod_one hd huZ
  rw [natCast_mod_eq_zmod hd, Nat.cast_mul] at hZ12_nz
  have hZ1_nz : (P1.2.2 : ZMod d) ≠ 0 := fun h0 => hZ12_nz (by simp [h0])
  have hZ2_nz : (P2.2.2 : ZMod d) ≠ 0 := fun h0 => hZ12_nz (by simp [h0])
  have hXeq : (P1.1 : ZMod d) * (P2.2.2 : ZMod d) =
      (secp256k1_beta : ZMod d) * (P2.1 : ZMod d) * (P1.2.2 : ZMod d) := by
    have h := congrArg (Nat.cast (R := ZMod d)) hXrel
    rw [natCast_mod_eq_zmod hd, natCast_mod_eq_zmod hd] at h
    push_cast at h; exact h
  have hYeq : (P1.2.1 : ZMod d) * (P2.2.2 : ZMod d) =
      (P2.2.1 : ZMod d) * (P1.2.2 : ZMod d) := by
    have h := congrArg (Nat.cast (R := ZMod d)) hYrel
    rw [natCast_mod_eq_zmod hd, natCast_mod_eq_zmod hd] at h
    push_cast at h; exact h
  have hP1_eq_wP2_vec :
      (P1.2.2 : ZMod d) • omegaMap (secp256k1_beta : ZMod d) (toZModVec d P2) =
      (P2.2.2 : ZMod d) • toZModVec d P1 := by
    ext i; fin_cases i
    · change (P1.2.2 : ZMod d) * omegaMap (secp256k1_beta : ZMod d) (toZModVec d P2) 0 =
        (P2.2.2 : ZMod d) * toZModVec d P1 0
      simp only [omegaMap, v3_0, toZModVec_0]; linear_combination -hXeq
    · change (P1.2.2 : ZMod d) * omegaMap (secp256k1_beta : ZMod d) (toZModVec d P2) 1 =
        (P2.2.2 : ZMod d) * toZModVec d P1 1
      simp only [omegaMap, v3_1, toZModVec_1]; linear_combination -hYeq
    · change (P1.2.2 : ZMod d) * omegaMap (secp256k1_beta : ZMod d) (toZModVec d P2) 2 =
        (P2.2.2 : ZMod d) * toZModVec d P1 2
      simp only [omegaMap, v3_2, toZModVec_2]; ring
  have hP1_eq_wP2_quot :
      (⟦toZModVec d P1⟧ : WeierstrassCurve.Projective.PointClass (ZMod d)) =
      ⟦omegaMap (secp256k1_beta : ZMod d) (toZModVec d P2)⟧ := by
    apply Quotient.sound
    refine ⟨Units.mk0 ((P1.2.2 : ZMod d) * (P2.2.2 : ZMod d)⁻¹) (mul_ne_zero hZ1_nz (inv_ne_zero hZ2_nz)), ?_⟩
    ext i
    have hi := congrFun hP1_eq_wP2_vec i
    simp only [Pi.smul_apply, smul_eq_mul, Units.smul_def, Units.val_mk0] at hi ⊢
    calc ((P1.2.2 : ZMod d) * (P2.2.2 : ZMod d)⁻¹) * omegaMap (secp256k1_beta : ZMod d) (toZModVec d P2) i
        = (P2.2.2 : ZMod d)⁻¹ * ((P1.2.2 : ZMod d) * omegaMap (secp256k1_beta : ZMod d) (toZModVec d P2) i) := by ring
      _ = (P2.2.2 : ZMod d)⁻¹ * ((P2.2.2 : ZMod d) * toZModVec d P1 i) := by rw [hi]
      _ = toZModVec d P1 i := inv_mul_cancel_left₀ hZ2_nz _
  have hP1_ns7 : (shortW (0 : ZMod d) 7).Nonsingular (toZModVec d P1) := by simpa using hP1
  have hP2_ns7 : (shortW (0 : ZMod d) 7).Nonsingular (toZModVec d P2) := by simpa using hP2
  rcases (hω_map (toZModVec d P2) hP2_ns7).2.2.1 with ⟨hW2, hW2eq⟩
  have ha1_eq_mb1 : secp256k1_a1.toNat • Gpt = secp256k1_mb1.toNat • ω Gpt := by
    have hP1_eq : WeierstrassCurve.Projective.Point.mk
        (show (shortW (0 : ZMod d) 7).NonsingularLift ⟦toZModVec d P1⟧ from hP1_ns7) =
        secp256k1_a1.toNat • Gpt := by simpa [Gpt] using hP1eq
    have hP2_eq : WeierstrassCurve.Projective.Point.mk
        (show (shortW (0 : ZMod d) 7).NonsingularLift ⟦toZModVec d P2⟧ from hP2_ns7) =
        secp256k1_mb1.toNat • Gpt := by simpa [Gpt] using hP2eq
    rw [← hP1_eq, ← hω_nsmul, ← hP2_eq, hW2eq]
    exact projPoint_mk_eq _ _ hP1_eq_wP2_quot
  have ⟨hr_zero, hwG_eq_lam⟩ := glv_extract_lam ω hω_add hω_sum
    (r := secp256k1_r) (a1 := secp256k1_a1.toNat) (mb1 := secp256k1_mb1.toNat)
    (lam := secp256k1_lam)
    (u := 0xce4e9cc03a54e033ad47cc44f6f69089a500a17145cfe0af47f0e6acd70f0609)
    ha1_eq_mb1 (by decide) (by decide) (by decide)
  have hG_ne_zero : Gpt ≠ 0 := by
    intro h0
    have haff := congrArg (WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortW (0 : ZMod d) 7)) h0
    rw [map_zero] at haff
    have hG_lift : (shortW (0 : ZMod d) 7).NonsingularLift ⟦Gvec⟧ := hG_ns
    change WeierstrassCurve.Projective.Point.toAffineLift ⟨hG_lift⟩ = 0 at haff
    rw [proj_toAffine_mk_some hG_lift (by simp [Gvec])] at haff
    cases haff
  rcases (hω_map Gvec hG_ns).2.2.1 with ⟨hwG, hwG_eq⟩
  have hwG_vec : omegaMap (secp256k1_beta : ZMod d) Gvec =
      ![(secp256k1_beta : ZMod d) * (secp256k1_Gx : ZMod d), (secp256k1_Gy : ZMod d), 1] := by
    ext i; fin_cases i <;> simp [omegaMap, Gvec]
  have hwG' : (shortW (0 : ZMod d) 7).NonsingularLift
      ⟦![(secp256k1_beta : ZMod d) * (secp256k1_Gx : ZMod d), (secp256k1_Gy : ZMod d), 1]⟧ :=
    hwG_vec ▸ hwG
  refine ⟨hG_ns, hwG', hr_zero, hG_ne_zero, ?_, h2⟩
  have hmk_eq : WeierstrassCurve.Projective.Point.mk hwG' =
      WeierstrassCurve.Projective.Point.mk hwG :=
    projPoint_mk_eq _ _ (congrArg Quotient.mk' hwG_vec.symm)
  rw [hmk_eq, ← hwG_eq, hwG_eq_lam]

private lemma secp256k1_no_small_prime_factor (d : ℕ) (hd_prime : Nat.Prime d)
    (hd_dvd : d ∣ secp256k1_p) (hd_sq : d * d ≤ secp256k1_p) : False := by
  have : Fact (Nat.Prime d) := ⟨hd_prime⟩
  rcases secp256k1_glv_rel_mod_prime hd_dvd with ⟨hG, _, hr_zero, hG_nz, _, h2⟩
  let Gpt := WeierstrassCurve.Projective.Point.mk hG
  have hord : addOrderOf Gpt = secp256k1_r := by
    have hdvd : addOrderOf Gpt ∣ secp256k1_r := addOrderOf_dvd_of_nsmul_eq_zero hr_zero
    rcases (Nat.dvd_prime prime_secp256k1_r).mp hdvd with h1 | hr
    · exfalso
      have h0 := addOrderOf_nsmul_eq_zero (x := Gpt)
      rw [h1, one_nsmul] at h0
      exact hG_nz h0
    · exact hr
  rcases card_shortW_le_two_mul_add_one h2 (7 : ZMod d) with ⟨instF, hcard_le⟩
  have hcard_pos : 0 < Fintype.card (shortW (0 : ZMod d) 7).Point :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  have hr_dvd_card : secp256k1_r ∣ Fintype.card (shortW (0 : ZMod d) 7).Point := by
    rw [← hord]; exact addOrderOf_dvd_card
  have hr_le : secp256k1_r ≤ 2 * d + 1 :=
    le_trans (Nat.le_of_dvd hcard_pos hr_dvd_card) hcard_le
  have hsq_le : (secp256k1_r - 1) * (secp256k1_r - 1) ≤ 4 * secp256k1_p := by
    have h1 : secp256k1_r - 1 ≤ 2 * d := Nat.sub_le_of_le_add hr_le
    calc (secp256k1_r - 1) * (secp256k1_r - 1)
        ≤ (2 * d) * (2 * d) := Nat.mul_le_mul h1 h1
      _ = 4 * (d * d) := by ring
      _ ≤ 4 * secp256k1_p := Nat.mul_le_mul_left 4 hd_sq
  have hsq_gt : 4 * secp256k1_p < (secp256k1_r - 1) * (secp256k1_r - 1) := by decide
  exact absurd hsq_gt (not_lt.mpr hsq_le)

private lemma prime_secp256k1_p : Nat.Prime secp256k1_p := by
  by_contra hnp
  exact secp256k1_no_small_prime_factor secp256k1_p.minFac
    (Nat.minFac_prime (by decide))
    (Nat.minFac_dvd secp256k1_p)
    (by have := Nat.minFac_sq_le_self (by decide : 0 < secp256k1_p) hnp; simpa [sq] using this)

/-! ## Main Theorem 9 -/

theorem j0_curves_certified_parameters_proof :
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
    (vesta_beta ^ 2 + vesta_beta + 1) % vesta_p = 0 ∧ (vesta_lam ^ 2 + vesta_lam + 1) % vesta_r = 0 := by
  have hsecp_nc : (secp256k1_p - 7) ^ ((secp256k1_p - 1) / 3) % secp256k1_p ≠ 1 := by prove_pow_mod_ne_one
  have hbls_nc : (bls12_381_p - 4) ^ ((bls12_381_p - 1) / 3) % bls12_381_p ≠ 1 := by prove_pow_mod_ne_one
  have hpal_nc : (pallas_p - 5) ^ ((pallas_p - 1) / 3) % pallas_p ≠ 1 := by prove_pow_mod_ne_one
  have hves_nc : (vesta_p - 5) ^ ((vesta_p - 1) / 3) % vesta_p ≠ 1 := by prove_pow_mod_ne_one
  refine ⟨prime_secp256k1_p, prime_secp256k1_r, prime_bls12_381_r,
    by decide, hsecp_nc, by decide, by decide, ?_,
    by decide, hbls_nc, by decide, by decide,
    by decide, hpal_nc, by decide, by decide,
    by decide, hves_nc, by decide, by decide⟩
  intro instFact
  refine ⟨?_, ?_⟩
  · intro x hx
    have h42_nz : (42 : ZMod secp256k1_p) ≠ 0 :=
      zmod_ne_zero_of_mul_mod_one (u := secp256k1_u42) (d := secp256k1_p) dvd_rfl (by decide)
    have h7_nz : (7 : ZMod secp256k1_p) ≠ 0 := fun h0 => h42_nz (by
      have : (42 : ZMod secp256k1_p) = 7 * 6 := by norm_num
      rw [this, h0, zero_mul])
    have hx_nz : x ≠ 0 := by
      intro h0; rw [h0] at hx; simp at hx; exact h7_nz hx
    have hflt : x ^ (secp256k1_p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_nz
    have hx3 : x ^ 3 = ((secp256k1_p - 7 : ℕ) : ZMod secp256k1_p) := by
      have hcast : ((secp256k1_p - 7 : ℕ) : ZMod secp256k1_p) + 7 = 0 := by
        have hadd : (secp256k1_p - 7) + 7 = secp256k1_p := by decide
        have := congrArg (Nat.cast (R := ZMod secp256k1_p)) hadd
        simpa [ZMod.natCast_self] using this
      linear_combination hx - hcast
    have hpow_one : ((secp256k1_p - 7 : ℕ) : ZMod secp256k1_p) ^ ((secp256k1_p - 1) / 3) = 1 := by
      rw [← hx3, ← pow_mul, show 3 * ((secp256k1_p - 1) / 3) = secp256k1_p - 1 by decide, hflt]
    have hmod_one : (secp256k1_p - 7) ^ ((secp256k1_p - 1) / 3) % secp256k1_p = 1 := by
      have hcast_eq : (((secp256k1_p - 7) ^ ((secp256k1_p - 1) / 3) : ℕ) : ZMod secp256k1_p) = ((1 : ℕ) : ZMod secp256k1_p) := by
        rw [Nat.cast_pow, Nat.cast_one]; exact hpow_one
      have hmod := (ZMod.natCast_eq_natCast_iff' _ 1 secp256k1_p).mp hcast_eq
      rwa [Nat.mod_eq_of_lt (by decide : 1 < secp256k1_p)] at hmod
    exact hsecp_nc hmod_one
  · rcases secp256k1_glv_rel_mod_prime (d := secp256k1_p) dvd_rfl with ⟨hG, hwG, hr0, _, hlam, _⟩
    exact ⟨hG, hwG, hlam, hr0⟩

end J0CompleteGLV
