/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import J0CompleteGLV.Defs

/-!
# Eisenstein `τ`-NAF (Width 2 & Width 3) and Constant-Time `TWREG` Bounds (Theorems 6–8)

Proves:
- Theorem 6 (`eisenstein_tau_naf_w2_sharp_minimax_proof`): existence, uniqueness, strict sharp
  length bound `3^(L - 1) < 4 N(α)`, and exact supremum sharpness `1 + log_3 4` for width-2
  Eisenstein `τ`-NAF.
- Theorem 7 (`eisenstein_tau_naf_w3_existence_and_bound_proof`): `C3` bijection onto the 18
  coprime classes mod `τ³`, unconditional termination/existence/uniqueness of width-3 `τ`-NAF,
  analytic bound (`3^(L - 1) < 8 N(α)`), and explicit infinite lower-bound family (`> 2.71`).
- Theorem 8 (`twreg_constant_time_fixed_length_proof`): 36-element regular base-`τ³` digit set
  `D_reg` properties, deterministic `TWREG` recoding invariant and contraction bound, unit top-digit
  criterion, and guaranteed `54 + 1` fixed length across `secp256k1`, `BLS12-381`, `Pallas`, `Vesta`.
-/

@[expose] public section

namespace J0CompleteGLV

/-! ## Core Arithmetic in `ℤ[τ]` (`τ² = 3τ - 3`, `N(a, b) = a² + 3ab + 3b²`) -/

private def eisenAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
private def eisenSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
private def eisenNeg (x : ℤ × ℤ) : ℤ × ℤ := (-x.1, -x.2)

private lemma eisenMul_comm (x y : ℤ × ℤ) : eisenMul x y = eisenMul y x := by
  ext <;> simp only [eisenMul] <;> ring

private lemma eisenMul_assoc (x y z : ℤ × ℤ) :
    eisenMul (eisenMul x y) z = eisenMul x (eisenMul y z) := by
  ext <;> simp only [eisenMul] <;> ring

private lemma eisenMul_add (x y z : ℤ × ℤ) :
    eisenMul (eisenAdd x y) z = eisenAdd (eisenMul x z) (eisenMul y z) := by
  ext <;> simp only [eisenMul, eisenAdd] <;> ring

private lemma eisenMul_one_right (x : ℤ × ℤ) : eisenMul x (1, 0) = x := by
  ext <;> simp only [eisenMul] <;> ring

private lemma eisenMul_zero_left (x : ℤ × ℤ) : eisenMul (0, 0) x = (0, 0) := by
  ext <;> simp only [eisenMul] <;> ring

private lemma eisenPow_add (x : ℤ × ℤ) (m n : ℕ) :
    eisenPow x (m + n) = eisenMul (eisenPow x m) (eisenPow x n) := by
  induction n with
  | zero => simp [eisenPow, eisenMul_one_right]
  | succ k ih => rw [Nat.add_succ, eisenPow, eisenPow, ih, eisenMul_assoc]

private lemma eisenNorm_nonneg (x : ℤ × ℤ) : 0 ≤ eisenNorm x := by
  have h : 4 * eisenNorm x = (2 * x.1 + 3 * x.2) ^ 2 + 3 * x.2 ^ 2 := by
    simp only [eisenNorm]; ring
  nlinarith [sq_nonneg (2 * x.1 + 3 * x.2), sq_nonneg x.2]

private lemma eisenNorm_eq_zero_iff (x : ℤ × ℤ) : eisenNorm x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h
    have h4 : (2 * x.1 + 3 * x.2) ^ 2 + 3 * x.2 ^ 2 = 0 := by
      have : 4 * eisenNorm x = (2 * x.1 + 3 * x.2) ^ 2 + 3 * x.2 ^ 2 := by simp only [eisenNorm]; ring
      linarith
    have hx2 : x.2 = 0 := by nlinarith [sq_nonneg (2 * x.1 + 3 * x.2), sq_nonneg x.2]
    have hx1 : x.1 = 0 := by rw [hx2] at h4; nlinarith [sq_nonneg x.1]
    exact Prod.ext hx1 hx2
  · rintro rfl; simp [eisenNorm]

private lemma eisenNorm_pos_of_ne_zero {x : ℤ × ℤ} (hx : x ≠ (0, 0)) : 1 ≤ eisenNorm x := by
  have h0 := eisenNorm_nonneg x
  have hne : eisenNorm x ≠ 0 := fun h => hx ((eisenNorm_eq_zero_iff x).mp h)
  omega

private lemma eisenNorm_mul (x y : ℤ × ℤ) : eisenNorm (eisenMul x y) = eisenNorm x * eisenNorm y := by
  simp only [eisenNorm, eisenMul]; ring

private lemma eisenNorm_neg (x : ℤ × ℤ) : eisenNorm (eisenNeg x) = eisenNorm x := by
  simp only [eisenNorm, eisenNeg]; ring

private lemma eisenNorm_pow (x : ℤ × ℤ) (n : ℕ) : eisenNorm (eisenPow x n) = eisenNorm x ^ n := by
  induction n with
  | zero => simp [eisenPow, eisenNorm]
  | succ k ih => rw [eisenPow, eisenNorm_mul, ih, pow_succ]

private lemma eisenNorm_tau_pow (n : ℕ) : eisenNorm (eisenPow (0, 1) n) = 3 ^ n := by
  rw [eisenNorm_pow]; simp [eisenNorm]

private lemma eisenNorm_parallelogram (x y : ℤ × ℤ) :
    eisenNorm (eisenAdd x y) + eisenNorm (eisenSub x y) = 2 * eisenNorm x + 2 * eisenNorm y := by
  simp only [eisenNorm, eisenAdd, eisenSub]; ring

private lemma eisenSqrt_add_le (x y : ℤ × ℤ) :
    Real.sqrt (eisenNorm (eisenAdd x y) : ℝ) ≤
      Real.sqrt (eisenNorm x : ℝ) + Real.sqrt (eisenNorm y : ℝ) := by
  have hnx : (0 : ℝ) ≤ (eisenNorm x : ℝ) := by exact_mod_cast eisenNorm_nonneg x
  have hny : (0 : ℝ) ≤ (eisenNorm y : ℝ) := by exact_mod_cast eisenNorm_nonneg y
  have hnxy : (0 : ℝ) ≤ (eisenNorm (eisenAdd x y) : ℝ) := by exact_mod_cast eisenNorm_nonneg _
  have hcs : ((2 * (x.1 : ℝ) + 3 * (x.2 : ℝ)) * (2 * (y.1 : ℝ) + 3 * (y.2 : ℝ)) +
      3 * (x.2 : ℝ) * (y.2 : ℝ)) ^ 2 ≤
      (4 * (eisenNorm x : ℝ)) * (4 * (eisenNorm y : ℝ)) := by
    have hx4 : 4 * (eisenNorm x : ℝ) = (2 * (x.1 : ℝ) + 3 * (x.2 : ℝ)) ^ 2 + 3 * (x.2 : ℝ) ^ 2 := by
      simp only [eisenNorm]; push_cast; ring
    have hy4 : 4 * (eisenNorm y : ℝ) = (2 * (y.1 : ℝ) + 3 * (y.2 : ℝ)) ^ 2 + 3 * (y.2 : ℝ) ^ 2 := by
      simp only [eisenNorm]; push_cast; ring
    rw [hx4, hy4]
    nlinarith [sq_nonneg ((2 * (x.1 : ℝ) + 3 * (x.2 : ℝ)) * (y.2 : ℝ) -
      (2 * (y.1 : ℝ) + 3 * (y.2 : ℝ)) * (x.2 : ℝ))]
  have hdot : (2 * (x.1 : ℝ) + 3 * (x.2 : ℝ)) * (2 * (y.1 : ℝ) + 3 * (y.2 : ℝ)) +
      3 * (x.2 : ℝ) * (y.2 : ℝ) ≤ 4 * Real.sqrt (eisenNorm x : ℝ) * Real.sqrt (eisenNorm y : ℝ) := by
    have hsq : (4 * Real.sqrt (eisenNorm x : ℝ) * Real.sqrt (eisenNorm y : ℝ)) ^ 2 =
        (4 * (eisenNorm x : ℝ)) * (4 * (eisenNorm y : ℝ)) := by
      calc (4 * Real.sqrt (eisenNorm x : ℝ) * Real.sqrt (eisenNorm y : ℝ)) ^ 2
          = 16 * (Real.sqrt (eisenNorm x : ℝ)) ^ 2 * (Real.sqrt (eisenNorm y : ℝ)) ^ 2 := by ring
        _ = 16 * (eisenNorm x : ℝ) * (eisenNorm y : ℝ) := by rw [Real.sq_sqrt hnx, Real.sq_sqrt hny]
        _ = (4 * (eisenNorm x : ℝ)) * (4 * (eisenNorm y : ℝ)) := by ring
    have hnn : 0 ≤ 4 * Real.sqrt (eisenNorm x : ℝ) * Real.sqrt (eisenNorm y : ℝ) := by positivity
    nlinarith
  have h4add : 4 * (eisenNorm (eisenAdd x y) : ℝ) =
      4 * (eisenNorm x : ℝ) + 4 * (eisenNorm y : ℝ) +
      2 * ((2 * (x.1 : ℝ) + 3 * (x.2 : ℝ)) * (2 * (y.1 : ℝ) + 3 * (y.2 : ℝ)) +
        3 * (x.2 : ℝ) * (y.2 : ℝ)) := by
    simp only [eisenNorm, eisenAdd]; push_cast; ring
  have hle : (eisenNorm (eisenAdd x y) : ℝ) ≤
      (Real.sqrt (eisenNorm x : ℝ) + Real.sqrt (eisenNorm y : ℝ)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hnx, Real.sq_sqrt hny]
    linarith
  calc Real.sqrt (eisenNorm (eisenAdd x y) : ℝ)
      ≤ Real.sqrt ((Real.sqrt (eisenNorm x : ℝ) + Real.sqrt (eisenNorm y : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (eisenNorm x : ℝ) + Real.sqrt (eisenNorm y : ℝ) :=
        Real.sqrt_sq (by positivity)

private lemma eisenSqrt_sub_le (x y : ℤ × ℤ) :
    Real.sqrt (eisenNorm (eisenSub x y) : ℝ) ≤
      Real.sqrt (eisenNorm x : ℝ) + Real.sqrt (eisenNorm y : ℝ) := by
  have heq : eisenSub x y = eisenAdd x (eisenNeg y) := by
    ext <;> simp [eisenSub, eisenAdd, eisenNeg, sub_eq_add_neg]
  rw [heq]
  simpa [eisenNorm_neg] using eisenSqrt_add_le x (eisenNeg y)

private lemma eisenSqrt_sub_ge (x y : ℤ × ℤ) :
    Real.sqrt (eisenNorm x : ℝ) - Real.sqrt (eisenNorm y : ℝ) ≤
      Real.sqrt (eisenNorm (eisenAdd x y) : ℝ) := by
  have h := eisenSqrt_sub_le (eisenAdd x y) y
  have heq : eisenSub (eisenAdd x y) y = x := by ext <;> simp [eisenSub, eisenAdd]
  rw [heq] at h; linarith

private lemma eisenSqrt_mul (x y : ℤ × ℤ) :
    Real.sqrt (eisenNorm (eisenMul x y) : ℝ) =
      Real.sqrt (eisenNorm x : ℝ) * Real.sqrt (eisenNorm y : ℝ) := by
  rw [eisenNorm_mul, Int.cast_mul, Real.sqrt_mul (by exact_mod_cast eisenNorm_nonneg x)]

private lemma eisenSqrt_tau_pow (n : ℕ) :
    Real.sqrt (eisenNorm (eisenPow (0, 1) n) : ℝ) = (Real.sqrt 3) ^ n := by
  rw [eisenNorm_tau_pow, Int.cast_pow, Int.cast_ofNat]
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

/-! ## Divisibility by `τ`, `τ²`, and `τ³` -/

private lemma eisenDivTau_mul {x : ℤ × ℤ} (h : 3 ∣ x.1) :
    eisenMul (eisenDivTau x) (0, 1) = x := by
  rcases h with ⟨k, hk⟩
  ext <;> simp only [eisenMul, eisenDivTau]
  · rw [hk, Int.mul_ediv_cancel_left k (by norm_num : (3 : ℤ) ≠ 0)]; ring
  · rw [hk, Int.mul_ediv_cancel_left k (by norm_num : (3 : ℤ) ≠ 0)]; ring

private lemma eisenNorm_divTau {x : ℤ × ℤ} (h : 3 ∣ x.1) :
    3 * eisenNorm (eisenDivTau x) = eisenNorm x := by
  have := eisenNorm_mul (eisenDivTau x) (0, 1)
  rw [eisenDivTau_mul h] at this
  have h3 : eisenNorm (0, 1) = 3 := by simp [eisenNorm]
  rw [h3] at this; linarith

private lemma eisenPow_tau3 : eisenPow (0, 1) 3 = (-9, 6) := by decide

private lemma eisen_dvd_tau3_iff' (α : ℤ × ℤ) :
    (∃ q : ℤ × ℤ, α = eisenMul q (eisenPow (0, 1) 3)) ↔ (9 ∣ α.1 ∧ 3 ∣ α.2) := by
  rw [eisenPow_tau3]
  constructor
  · rintro ⟨⟨c, d⟩, h⟩
    have h1 : α.1 = -9 * c - 18 * d := by have := congrArg Prod.fst h; simp only [eisenMul] at this; linarith
    have h2 : α.2 = 6 * c + 9 * d := by have := congrArg Prod.snd h; simp only [eisenMul] at this; linarith
    exact ⟨⟨-c - 2 * d, by linarith⟩, ⟨2 * c + 3 * d, by linarith⟩⟩
  · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
    refine ⟨(3 * k + 2 * m, -(2 * k + m)), ?_⟩
    ext <;> simp only [eisenMul] <;> linarith

private lemma eisenDivTau3_mul {x : ℤ × ℤ} (h1 : 9 ∣ x.1) (h2 : 3 ∣ x.2) :
    eisenMul (eisenDivTau3 x) (-9, 6) = x := by
  have hx1 : 3 ∣ x.1 := dvd_trans (by decide : (3 : ℤ) ∣ 9) h1
  have hstep1 := eisenDivTau_mul hx1
  have hx2 : 3 ∣ (eisenDivTau x).1 := by
    simp only [eisenDivTau]; exact dvd_add hx1 h2
  have hstep2 := eisenDivTau_mul hx2
  have hx3 : 3 ∣ (eisenDivTau (eisenDivTau x)).1 := by
    rcases h1 with ⟨k, hk⟩; rcases h2 with ⟨m, hm⟩
    simp only [eisenDivTau, hk, hm]
    have hd : (9 * k) / 3 = 3 * k := by omega
    rw [hd]; exact ⟨2 * k + m, by ring⟩
  have hstep3 := eisenDivTau_mul hx3
  calc eisenMul (eisenDivTau3 x) (-9, 6)
      = eisenMul (eisenDivTau3 x) (eisenMul (eisenMul (0, 1) (0, 1)) (0, 1)) := by rfl
    _ = eisenMul (eisenMul (eisenMul (eisenDivTau3 x) (0, 1)) (0, 1)) (0, 1) := by
        simp only [eisenMul_assoc]
    _ = x := by simp only [eisenDivTau3, hstep3, hstep2, hstep1]

private lemma eisenNorm_divTau3 {x : ℤ × ℤ} (h1 : 9 ∣ x.1) (h2 : 3 ∣ x.2) :
    27 * eisenNorm (eisenDivTau3 x) = eisenNorm x := by
  have := eisenNorm_mul (eisenDivTau3 x) (-9, 6)
  rw [eisenDivTau3_mul h1 h2] at this
  have h27 : eisenNorm (-9, 6) = 27 := by decide
  rw [h27] at this; linarith

private lemma eisenMul_tau_inj {x y : ℤ × ℤ} (h : eisenMul x (0, 1) = eisenMul y (0, 1)) : x = y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [eisenMul] at h1 h2
  ext <;> linarith

/-! ## `eisenEval` and Unified Strict Tail Bound for Width-`w` `τ`-NAF -/

private lemma eisenEval_cons (d : ℤ × ℤ) (ds : List (ℤ × ℤ)) :
    eisenEval (d :: ds) = eisenAdd d (eisenMul (eisenEval ds) (0, 1)) := by
  ext <;> simp [eisenEval, eisenAdd, eisenMul] <;> ring

private lemma eisenEval_append (ds1 ds2 : List (ℤ × ℤ)) :
    eisenEval (ds1 ++ ds2) =
      eisenAdd (eisenEval ds1) (eisenMul (eisenEval ds2) (eisenPow (0, 1) ds1.length)) := by
  induction ds1 with
  | nil => simp [eisenEval, eisenAdd, eisenPow, eisenMul_one_right]
  | cons d t ih =>
    simp only [List.cons_append, List.length_cons, eisenEval_cons, ih]
    rw [eisenMul_add, eisenPow, eisenMul_assoc]
    ext <;> simp [eisenAdd] <;> ring

private lemma eisenEval_all_zero {ds : List (ℤ × ℤ)} (h : ∀ d ∈ ds, d = (0, 0)) :
    eisenEval ds = (0, 0) := by
  induction ds with
  | nil => rfl
  | cons d t ih =>
    rw [eisenEval_cons, h d List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem d hx))]
    simp [eisenAdd, eisenMul]

private lemma eisenEval_take_of_drop_zero {ds : List (ℤ × ℤ)} {k : ℕ}
    (h : ∀ i (hi : i < ds.length), k ≤ i → ds[i] = (0, 0)) :
    eisenEval ds = eisenEval (ds.take k) := by
  have hsplit : ds = ds.take k ++ ds.drop k := (List.take_append_drop k ds).symm
  conv_lhs => rw [hsplit]
  rw [eisenEval_append]
  have hdrop : eisenEval (ds.drop k) = (0, 0) := by
    apply eisenEval_all_zero
    intro d hd
    rw [List.mem_iff_getElem] at hd
    rcases hd with ⟨j, hj, rfl⟩
    rw [List.getElem_drop]
    exact h (k + j) (by rw [List.length_drop] at hj; omega) (by omega)
  rw [hdrop, eisenMul_zero_left]
  ext <;> simp [eisenAdd]

/-- Strict geometric upper bound on `√(N(eisenEval xs))` for any `w`-spaced list `xs` with digits of norm `≤ M`. -/
private lemma spaced_eval_sqrt_lt {w : ℕ} (hw : 2 ≤ w) {M : ℤ} (hM : 1 ≤ M) :
    ∀ n (xs : List (ℤ × ℤ)), xs.length = n →
      (∀ d ∈ xs, eisenNorm d ≤ M) →
      (∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j →
        xs[i] ≠ (0, 0) → xs[j] ≠ (0, 0) → i + w ≤ j) →
      Real.sqrt (eisenNorm (eisenEval xs) : ℝ) <
        Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ n * (Real.sqrt 3) ^ (w - 1) / ((Real.sqrt 3) ^ w - 1) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3w_gt1 : (1 : ℝ) < (Real.sqrt 3) ^ w := one_lt_pow₀ hs3_gt1 (by omega)
  have hden_pos : (0 : ℝ) < (Real.sqrt 3) ^ w - 1 := by linarith
  have hM_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < M))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hlen hbd hspace
    cases n with
    | zero =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen
      rw [hxs]; simp [eisenEval, eisenNorm]
      exact div_pos (mul_pos hM_pos (pow_pos hs3_pos _)) hden_pos
    | succ m =>
      have hne : xs ≠ [] := fun h => by rw [h] at hlen; simp at hlen
      set init := xs.dropLast
      set d := xs.getLast hne
      have hsplit : xs = init ++ [d] := (List.dropLast_append_getLast hne).symm
      have hinit_len : init.length = m := by simp [init, hlen]
      have hinit_bd : ∀ x ∈ init, eisenNorm x ≤ M := fun x hx =>
        hbd x (by rw [hsplit]; exact List.mem_append_left _ hx)
      have hinit_sp : ∀ i j (hi : i < init.length) (hj : j < init.length), i < j →
          init[i] ≠ (0, 0) → init[j] ≠ (0, 0) → i + w ≤ j := by
        intro i j hi hj hij hni hnj
        have hi' : i < xs.length := by omega
        have hj' : j < xs.length := by omega
        have ei : init[i] = xs[i] := List.getElem_dropLast hi
        have ej : init[j] = xs[j] := List.getElem_dropLast hj
        exact hspace i j hi' hj' hij (ei ▸ hni) (ej ▸ hnj)
      have heval : eisenEval xs = eisenAdd (eisenEval init) (eisenMul d (eisenPow (0, 1) m)) := by
        conv_lhs => rw [hsplit]
        rw [eisenEval_append, hinit_len]
        have : eisenEval [d] = d := by ext <;> simp [eisenEval]
        rw [this]
      by_cases hd0 : d = (0, 0)
      · have hxs_ev : eisenEval xs = eisenEval init := by
          rw [heval, hd0, eisenMul_zero_left]; ext <;> simp [eisenAdd]
        rw [hxs_ev]
        have hih := ih m (Nat.lt_succ_self m) init hinit_len hinit_bd hinit_sp
        calc Real.sqrt (eisenNorm (eisenEval init) : ℝ)
            < Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ m * (Real.sqrt 3) ^ (w - 1) / ((Real.sqrt 3) ^ w - 1) := hih
          _ < Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ (m + 1) * (Real.sqrt 3) ^ (w - 1) / ((Real.sqrt 3) ^ w - 1) := by
              apply div_lt_div_of_pos_right _ hden_pos
              have hpow : (Real.sqrt 3) ^ m < (Real.sqrt 3) ^ (m + 1) := by
                rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hs3_pos m) hs3_gt1
              exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hM_pos) (pow_pos hs3_pos (w - 1))
      · -- d ≠ (0, 0): every index i in init with m + 1 - w ≤ i has init[i] = (0, 0)
        have hdrop0 : ∀ i (hi : i < init.length), m + 1 - w ≤ i → init[i] = (0, 0) := by
          intro i hi hge
          by_contra hni
          have hi' : i < xs.length := by omega
          have hm' : m < xs.length := by omega
          have ei : xs[i] = init[i] := (List.getElem_dropLast hi).symm
          have em : xs[m] = d := by
            simp only [d, List.getLast_eq_getElem]
            congr 1; omega
          have hsp := hspace i m hi' hm' (by omega) (ei ▸ hni) (em ▸ hd0)
          omega
        have hd_bd : Real.sqrt (eisenNorm (eisenMul d (eisenPow (0, 1) m)) : ℝ) ≤
            Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ m := by
          rw [eisenSqrt_mul, eisenSqrt_tau_pow]
          exact mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (by exact_mod_cast hbd d (List.getLast_mem hne))) (by positivity)
        have htri := eisenSqrt_add_le (eisenEval init) (eisenMul d (eisenPow (0, 1) m))
        rw [← heval] at htri
        by_cases hmw : m < w - 1
        · have hinit0 : eisenEval init = (0, 0) := by
            apply eisenEval_all_zero; intro x hx
            rw [List.mem_iff_getElem] at hx
            rcases hx with ⟨i, hi, rfl⟩
            exact hdrop0 i hi (by omega)
          rw [hinit0, show eisenNorm (0, 0) = 0 by rfl, Int.cast_zero, Real.sqrt_zero, zero_add] at htri
          have hstep : Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ m <
              Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ (m + 1) * (Real.sqrt 3) ^ (w - 1) / ((Real.sqrt 3) ^ w - 1) := by
            rw [lt_div_iff₀ hden_pos]
            have hpow : (Real.sqrt 3) ^ (m + 1) * (Real.sqrt 3) ^ (w - 1) = (Real.sqrt 3) ^ m * (Real.sqrt 3) ^ w := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [mul_assoc (Real.sqrt (M : ℝ)), mul_assoc (Real.sqrt (M : ℝ)), hpow]
            have : (Real.sqrt 3) ^ w - 1 < (Real.sqrt 3) ^ w := by linarith
            nlinarith [mul_pos hM_pos (pow_pos hs3_pos m)]
          exact lt_of_le_of_lt (le_trans htri hd_bd) hstep
        · set k := m + 1 - w
          have hk_lt : k < m + 1 := by omega
          have htake_ev : eisenEval init = eisenEval (init.take k) := eisenEval_take_of_drop_zero hdrop0
          have htake_len : (init.take k).length = k := by rw [List.length_take, hinit_len]; omega
          have htake_bd : ∀ x ∈ init.take k, eisenNorm x ≤ M := fun x hx =>
            hinit_bd x (List.mem_of_mem_take hx)
          have htake_sp : ∀ i j (hi : i < (init.take k).length) (hj : j < (init.take k).length),
              i < j → (init.take k)[i] ≠ (0, 0) → (init.take k)[j] ≠ (0, 0) → i + w ≤ j := by
            intro i j hi hj hij hni hnj
            have hi' : i < init.length := by omega
            have hj' : j < init.length := by omega
            rw [List.getElem_take] at hni hnj
            exact hinit_sp i j hi' hj' hij hni hnj
          have hih := ih k hk_lt (init.take k) htake_len htake_bd htake_sp
          rw [← htake_ev] at hih
          have hpow1 : (Real.sqrt 3) ^ k * (Real.sqrt 3) ^ (w - 1) = (Real.sqrt 3) ^ m := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : (Real.sqrt 3) ^ (m + 1) * (Real.sqrt 3) ^ (w - 1) = (Real.sqrt 3) ^ m * (Real.sqrt 3) ^ w := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [mul_assoc, hpow1] at hih
          calc Real.sqrt (eisenNorm (eisenEval xs) : ℝ)
              ≤ Real.sqrt (eisenNorm (eisenEval init) : ℝ) + Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ m := by linarith
            _ < Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ m / ((Real.sqrt 3) ^ w - 1) +
                Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ m := by linarith
            _ = Real.sqrt (M : ℝ) * ((Real.sqrt 3) ^ m * (Real.sqrt 3) ^ w) / ((Real.sqrt 3) ^ w - 1) := by
                field_simp [ne_of_gt hden_pos]; ring
            _ = Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ (m + 1) * (Real.sqrt 3) ^ (w - 1) / ((Real.sqrt 3) ^ w - 1) := by
                rw [← hpow2, mul_assoc]

/-- Unified strict lower bound on `√(N(eisenEval ds))` for any nonempty width-`w` `τ`-NAF `ds`. -/
private lemma isTauNAF_sqrt_lower {w : ℕ} (hw : 2 ≤ w) {M : ℤ} (hM : 1 ≤ M) {D : List (ℤ × ℤ)}
    (hD : ∀ d ∈ D, 1 ≤ eisenNorm d ∧ eisenNorm d ≤ M) {ds : List (ℤ × ℤ)}
    (hnaf : isTauNAF w D ds) (hne : ds ≠ []) :
    (Real.sqrt 3) ^ (ds.length - 1) * (1 - Real.sqrt (M : ℝ) / ((Real.sqrt 3) ^ w - 1)) <
      Real.sqrt (eisenNorm (eisenEval ds) : ℝ) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3w_gt1 : (1 : ℝ) < (Real.sqrt 3) ^ w := one_lt_pow₀ hs3_gt1 (by omega)
  have hden_pos : (0 : ℝ) < (Real.sqrt 3) ^ w - 1 := by linarith
  have hM_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < M))
  set init := ds.dropLast
  set d := ds.getLast hne
  have hsplit : ds = init ++ [d] := (List.dropLast_append_getLast hne).symm
  have hlen_pos : 1 ≤ ds.length := List.length_pos_of_ne_nil hne
  have hinit_len : init.length = ds.length - 1 := by simp [init]
  have hd_nz : d ≠ (0, 0) := hnaf.2.1 hne
  have hd_mem : d ∈ D := (hnaf.1 d (List.getLast_mem hne)).resolve_left hd_nz
  have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (eisenNorm d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (hD d hd_mem).1)
  have heval : eisenEval ds = eisenAdd (eisenMul d (eisenPow (0, 1) (ds.length - 1))) (eisenEval init) := by
    conv_lhs => rw [hsplit]
    rw [eisenEval_append, hinit_len]
    have : eisenEval [d] = d := by ext <;> simp [eisenEval]
    rw [this]; ext <;> simp [eisenAdd] <;> ring
  have htop_ge : (Real.sqrt 3) ^ (ds.length - 1) ≤
      Real.sqrt (eisenNorm (eisenMul d (eisenPow (0, 1) (ds.length - 1))) : ℝ) := by
    rw [eisenSqrt_mul, eisenSqrt_tau_pow]
    exact le_mul_of_one_le_left (by positivity) hd_ge1
  have hdrop0 : ∀ i (hi : i < init.length), ds.length - w ≤ i → init[i] = (0, 0) := by
    intro i hi hge
    by_contra hni
    have hi' : i < ds.length := by omega
    have hm' : ds.length - 1 < ds.length := by omega
    have ei : ds[i] = init[i] := (List.getElem_dropLast hi).symm
    have em : ds[ds.length - 1] = d := by simp [d, List.getLast_eq_getElem]
    have hsp := hnaf.2.2 i (ds.length - 1) hi' hm' (by omega) (ei ▸ hni) (em ▸ hd_nz)
    omega
  have hinit_lt : Real.sqrt (eisenNorm (eisenEval init) : ℝ) <
      (Real.sqrt 3) ^ (ds.length - 1) * (Real.sqrt (M : ℝ) / ((Real.sqrt 3) ^ w - 1)) := by
    by_cases hlw : ds.length ≤ w
    · have hinit0 : eisenEval init = (0, 0) := by
        apply eisenEval_all_zero; intro x hx
        rw [List.mem_iff_getElem] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact hdrop0 i hi (by omega)
      rw [hinit0, show eisenNorm (0, 0) = 0 by rfl, Int.cast_zero, Real.sqrt_zero]
      exact mul_pos (pow_pos hs3_pos _) (div_pos hM_pos hden_pos)
    · set k := ds.length - w
      have htake_ev : eisenEval init = eisenEval (init.take k) := eisenEval_take_of_drop_zero hdrop0
      have htake_len : (init.take k).length = k := by rw [List.length_take, hinit_len]; omega
      have htake_bd : ∀ x ∈ init.take k, eisenNorm x ≤ M := by
        intro x hx
        have hxm : x ∈ ds := by rw [hsplit]; exact List.mem_append_left _ (List.mem_of_mem_take hx)
        rcases hnaf.1 x hxm with rfl | hxd
        · simp [eisenNorm]; omega
        · exact (hD x hxd).2
      have htake_sp : ∀ i j (hi : i < (init.take k).length) (hj : j < (init.take k).length),
          i < j → (init.take k)[i] ≠ (0, 0) → (init.take k)[j] ≠ (0, 0) → i + w ≤ j := by
        intro i j hi hj hij hni hnj
        have hi_init : i < init.length := by rw [htake_len] at hi; omega
        have hj_init : j < init.length := by rw [htake_len] at hj; omega
        have hi' : i < ds.length := by omega
        have hj' : j < ds.length := by omega
        rw [List.getElem_take] at hni hnj
        have ei : init[i] = ds[i] := List.getElem_dropLast hi_init
        have ej : init[j] = ds[j] := List.getElem_dropLast hj_init
        exact hnaf.2.2 i j hi' hj' hij (ei ▸ hni) (ej ▸ hnj)
      have hlt := spaced_eval_sqrt_lt hw hM k (init.take k) htake_len htake_bd htake_sp
      rw [← htake_ev] at hlt
      have hpow : (Real.sqrt 3) ^ k * (Real.sqrt 3) ^ (w - 1) = (Real.sqrt 3) ^ (ds.length - 1) := by
        rw [← pow_add]; congr 1; omega
      calc Real.sqrt (eisenNorm (eisenEval init) : ℝ)
          < Real.sqrt (M : ℝ) * (Real.sqrt 3) ^ k * (Real.sqrt 3) ^ (w - 1) / ((Real.sqrt 3) ^ w - 1) := hlt
        _ = (Real.sqrt 3) ^ (ds.length - 1) * (Real.sqrt (M : ℝ) / ((Real.sqrt 3) ^ w - 1)) := by
            rw [mul_assoc, hpow]; ring
  have hrev := eisenSqrt_sub_ge (eisenMul d (eisenPow (0, 1) (ds.length - 1))) (eisenEval init)
  rw [← heval] at hrev
  linarith

/-! ## Theorem 6: Width-2 Eisenstein `τ`-NAF -/

private lemma eisenUnits_props :
    (∀ u ∈ eisenUnits, eisenNorm u = 1 ∧ ¬(3 ∣ u.1)) ∧
    (∀ u ∈ eisenUnits, ∀ v ∈ eisenUnits, (u.1 - v.1) % 3 = 0 → (u.2 - v.2) % 3 = 0 → u = v) := by
  decide

private lemma eisenUnits_class (a b : ℤ) (ha : ¬(3 ∣ a)) :
    ∃ u ∈ eisenUnits, 3 ∣ (a - u.1) ∧ 3 ∣ (b - u.2) := by
  have hmod1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hmod2 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hmod1 with h1 | h1 <;> rcases hmod2 with h2 | h2 | h2
  · exact ⟨(1, 0), by decide, by omega, by omega⟩
  · exact ⟨(-2, 1), by decide, by omega, by omega⟩
  · exact ⟨(1, -1), by decide, by omega, by omega⟩
  · exact ⟨(-1, 0), by decide, by omega, by omega⟩
  · exact ⟨(-1, 1), by decide, by omega, by omega⟩
  · exact ⟨(2, -1), by decide, by omega, by omega⟩

private lemma isTauNAF_cons_zero {w : ℕ} {D : List (ℤ × ℤ)} {ds : List (ℤ × ℤ)}
    (h : isTauNAF w D ds) (hne : ds ≠ []) : isTauNAF w D ((0, 0) :: ds) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd; rcases List.mem_cons.mp hd with rfl | h'
    · left; rfl
    · exact h.1 d h'
  · intro _; rw [List.getLast_cons hne]; exact h.2.1 hne
  · intro i j hi hj hij hni hnj
    cases i with
    | zero => exact absurd rfl hni
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hni hnj
        have := h.2.2 i' j' (by simpa using hi) (by simpa using hj) (by omega) hni hnj
        omega

private lemma isTauNAF_tail_of_zero {w : ℕ} {D : List (ℤ × ℤ)} {ds : List (ℤ × ℤ)}
    (h : isTauNAF w D ((0, 0) :: ds)) : isTauNAF w D ds := by
  refine ⟨fun d hd => h.1 d (List.mem_cons_of_mem _ hd), ?_, ?_⟩
  · intro hne; have := h.2.1 (List.cons_ne_nil _ ds); rwa [List.getLast_cons hne] at this
  · intro i j hi hj hij hni hnj
    have := h.2.2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hni hnj
    omega

private lemma isTauNAF_w2_cons_unit {u : ℤ × ℤ} (hu : u ∈ eisenUnits) {ds : List (ℤ × ℤ)}
    (h : isTauNAF 2 eisenUnits ds) :
    isTauNAF 2 eisenUnits (if ds = [] then [u] else u :: (0, 0) :: ds) := by
  have hu_nz : u ≠ (0, 0) := fun h0 => by rw [h0] at hu; simp [eisenUnits] at hu
  split_ifs with hnil
  · refine ⟨fun d hd => by rw [List.mem_singleton.mp hd]; exact Or.inr hu, fun _ => by simpa, ?_⟩
    intro i j hi hj hij; simp at hi hj; omega
  · refine ⟨?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inr hu
      · rcases List.mem_cons.mp hd' with rfl | hd''
        · exact Or.inl rfl
        · exact h.1 d hd''
    · intro _; rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hnil]; exact h.2.1 hnil
    · intro i j hi hj hij hni hnj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => simp at hnj
          | succ j'' => omega
      | succ i' =>
        cases i' with
        | zero => simp at hni
        | succ i'' =>
          cases j with
          | zero => omega
          | succ j' =>
            cases j' with
            | zero => omega
            | succ j'' =>
              simp only [List.getElem_cons_succ] at hni hnj
              have := h.2.2 i'' j'' (by simpa using hi) (by simpa using hj) (by omega) hni hnj
              omega

private lemma tau_naf_w2_exists (α : ℤ × ℤ) :
    ∃ ds : List (ℤ × ℤ), isTauNAF 2 eisenUnits ds ∧ eisenEval ds = α := by
  suffices h : ∀ (N : ℕ) (x : ℤ × ℤ), eisenNorm x ≤ (N : ℤ) →
      ∃ ds : List (ℤ × ℤ), isTauNAF 2 eisenUnits ds ∧ eisenEval ds = x from
    h (eisenNorm α).toNat α (by have := eisenNorm_nonneg α; omega)
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hxN
    by_cases hx0 : x = (0, 0)
    · refine ⟨[], ⟨by simp, by simp, by simp⟩, by simp [eisenEval, hx0]⟩
    · have hxpos : 1 ≤ eisenNorm x := eisenNorm_pos_of_ne_zero hx0
      by_cases h3 : 3 ∣ x.1
      · set q := eisenDivTau x
        have hqnorm : 3 * eisenNorm q = eisenNorm x := eisenNorm_divTau h3
        have hqnn := eisenNorm_nonneg q
        have hqlt : (eisenNorm q).toNat < N := by omega
        rcases ih (eisenNorm q).toNat hqlt q (by omega) with ⟨ds, hnaf, hev⟩
        have hds_ne : ds ≠ [] := by
          intro hnil; rw [hnil] at hev; simp [eisenEval] at hev
          have : eisenNorm q = 0 := by rw [← hev]; rfl
          omega
        refine ⟨(0, 0) :: ds, isTauNAF_cons_zero hnaf hds_ne, ?_⟩
        rw [eisenEval_cons, hev, eisenDivTau_mul h3]; ext <;> simp [eisenAdd]
      · rcases eisenUnits_class x.1 x.2 h3 with ⟨u, hu, hd1, hd2⟩
        have huN : eisenNorm u = 1 := (eisenUnits_props.1 u hu).1
        set diff := eisenSub x u
        have hdiff1 : 3 ∣ diff.1 := hd1
        have hdiff2 : 3 ∣ (eisenDivTau diff).1 := by simp only [eisenDivTau]; exact dvd_add hd1 hd2
        set β := eisenDivTau (eisenDivTau diff)
        have hβnorm : 9 * eisenNorm β = eisenNorm diff := by
          have h1 := eisenNorm_divTau hdiff1
          have h2 := eisenNorm_divTau hdiff2
          linarith
        have hpara := eisenNorm_parallelogram x u
        have hadd_nn := eisenNorm_nonneg (eisenAdd x u)
        have hβnn := eisenNorm_nonneg β
        have hβlt : (eisenNorm β).toNat < N := by
          -- 9 * N(β) = N(x - u) ≤ 2*N(x) + 2*1 < 9*N(x) since N(x) ≥ 1!
          have : 9 * eisenNorm β ≤ 2 * eisenNorm x + 2 := by
            have : eisenNorm diff ≤ 2 * eisenNorm x + 2 * eisenNorm u := by linarith
            rw [huN] at this; linarith
          omega
        rcases ih (eisenNorm β).toNat hβlt β (by omega) with ⟨ds, hnaf, hev⟩
        refine ⟨if ds = [] then [u] else u :: (0, 0) :: ds, isTauNAF_w2_cons_unit hu hnaf, ?_⟩
        have hre : eisenAdd u (eisenMul (eisenMul β (0, 1)) (0, 1)) = x := by
          rw [eisenDivTau_mul hdiff2, eisenDivTau_mul hdiff1]
          ext <;> simp [eisenAdd, diff, eisenSub]
        split_ifs with hnil
        · rw [hnil] at hev; simp [eisenEval] at hev
          have hβ0 : β = (0, 0) := hev.symm
          rw [hβ0, eisenMul_zero_left, eisenMul_zero_left] at hre
          simpa [eisenEval, eisenAdd] using hre
        · rw [eisenEval_cons, eisenEval_cons, hev]
          have : eisenAdd (0, 0) (eisenMul β (0, 1)) = eisenMul β (0, 1) := by ext <;> simp [eisenAdd]
          rw [this, hre]

private lemma tau_naf_w2_unique {ds1 ds2 : List (ℤ × ℤ)}
    (h1 : isTauNAF 2 eisenUnits ds1) (h2 : isTauNAF 2 eisenUnits ds2)
    (heq : eisenEval ds1 = eisenEval ds2) : ds1 = ds2 := by
  induction ds1 generalizing ds2 with
  | nil =>
    by_contra hne
    have hlow := isTauNAF_sqrt_lower (by omega : 2 ≤ 2) (by omega : (1 : ℤ) ≤ 1)
      (fun d hd => by have := (eisenUnits_props.1 d hd).1; omega) h2 (Ne.symm hne)
    rw [← heq] at hlow
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show eisenEval [] = (0, 0) from rfl, show eisenNorm (0, 0) = 0 from rfl] at hlow
    simp only [Int.cast_zero, Real.sqrt_zero, Int.cast_one, Real.sqrt_one, hsq3] at hlow
    have hpos : (0 : ℝ) < (Real.sqrt 3) ^ (ds2.length - 1) * (1 - 1 / (3 - 1)) := by
      have : (0 : ℝ) < (Real.sqrt 3) ^ (ds2.length - 1) := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
      linarith
    linarith
  | cons d1 t1 ih =>
    cases ds2 with
    | nil =>
      have hlow := isTauNAF_sqrt_lower (by omega : 2 ≤ 2) (by omega : (1 : ℤ) ≤ 1)
        (fun d hd => by have := (eisenUnits_props.1 d hd).1; omega) h1 (List.cons_ne_nil _ _)
      rw [heq] at hlow
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [show eisenEval [] = (0, 0) from rfl, show eisenNorm (0, 0) = 0 from rfl] at hlow
      simp only [Int.cast_zero, Real.sqrt_zero, Int.cast_one, Real.sqrt_one, hsq3] at hlow
      have hpos : (0 : ℝ) < (Real.sqrt 3) ^ ((d1 :: t1).length - 1) * (1 - 1 / (3 - 1)) := by
        have : (0 : ℝ) < (Real.sqrt 3) ^ ((d1 :: t1).length - 1) := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
        linarith
      linarith
    | cons d2 t2 =>
      have hmod_eval : ∀ d t, (eisenEval (d :: t)).1 % 3 = d.1 % 3 := fun d t => by
        simp [eisenEval]
      have hfst : d1.1 % 3 = d2.1 % 3 := by
        rw [← hmod_eval d1 t1, ← hmod_eval d2 t2, heq]
      rcases h1.1 d1 List.mem_cons_self with rfl | hu1 <;>
      rcases h2.1 d2 List.mem_cons_self with rfl | hu2
      · congr 1
        apply ih (isTauNAF_tail_of_zero h1) (isTauNAF_tail_of_zero h2)
        apply eisenMul_tau_inj
        have := heq; simp only [eisenEval_cons, eisenAdd, zero_add] at this; exact this
      · exfalso; have := (eisenUnits_props.1 d2 hu2).2; omega
      · exfalso; have := (eisenUnits_props.1 d1 hu1).2; omega
      · -- Both d1, d2 ∈ eisenUnits => next digit (if any) is (0, 0), so eval ≡ d mod (3, 3)
        have hmod3 : ∀ (d : ℤ × ℤ) (t : List (ℤ × ℤ)),
            isTauNAF 2 eisenUnits (d :: t) → d ∈ eisenUnits →
            (eisenEval (d :: t)).1 % 3 = d.1 % 3 ∧ (eisenEval (d :: t)).2 % 3 = d.2 % 3 := by
          intro d t hnaf hu
          have hd_nz : d ≠ (0, 0) := fun h0 => by rw [h0] at hu; simp [eisenUnits] at hu
          cases t with
          | nil => simp [eisenEval]
          | cons d' t' =>
            have hd'0 : d' = (0, 0) := by
              by_contra hne
              have := hnaf.2.2 0 1 (by simp) (by simp) (by omega) hd_nz hne
              omega
            rw [hd'0]; simp only [eisenEval]; omega
        have hm1 := hmod3 d1 t1 h1 hu1
        have hm2 := hmod3 d2 t2 h2 hu2
        have hd_eq : d1 = d2 := eisenUnits_props.2 d1 hu1 d2 hu2
          (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
        subst hd_eq
        congr 1
        have ht_eq : eisenEval t1 = eisenEval t2 := by
          apply eisenMul_tau_inj
          have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq
          simp only [eisenEval_cons, eisenAdd] at h1' h2'
          ext <;> linarith
        cases t1 with
        | nil =>
          cases t2 with
          | nil => rfl
          | cons a2 b2 =>
            have ha2 : a2 = (0, 0) := by
              by_contra hne
              have hd_nz : d1 ≠ (0, 0) := fun h0 => by rw [h0] at hu1; simp [eisenUnits] at hu1
              have := h2.2.2 0 1 (by simp) (by simp) (by omega) hd_nz hne
              omega
            subst ha2
            have hb2_ne : b2 ≠ [] := by
              intro hnil; subst hnil; have := h2.2.1 (List.cons_ne_nil _ _); simp at this
            have hb2_naf : isTauNAF 2 eisenUnits b2 := by
              refine ⟨fun d hd => h2.1 d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)), ?_, ?_⟩
              · intro _; have := h2.2.1 (List.cons_ne_nil _ _); rwa [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hb2_ne] at this
              · intro i j hi hj hij hni hnj
                have := h2.2.2 (i + 2) (j + 2) (by simpa using hi) (by simpa using hj) (by omega) hni hnj; omega
            have hlow := isTauNAF_sqrt_lower (by omega : 2 ≤ 2) (by omega : (1 : ℤ) ≤ 1)
              (fun d hd => by have := (eisenUnits_props.1 d hd).1; omega) hb2_naf hb2_ne
            have hb2_ev : eisenEval b2 = (0, 0) := by
              apply eisenMul_tau_inj
              have : eisenEval ((0, 0) :: b2) = (0, 0) := ht_eq.symm
              simpa [eisenEval_cons, eisenAdd, eisenMul] using this
            rw [hb2_ev, show eisenNorm (0, 0) = 0 from rfl] at hlow
            have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            simp only [Int.cast_zero, Real.sqrt_zero, Int.cast_one, Real.sqrt_one, hsq3] at hlow
            have : (0 : ℝ) < (Real.sqrt 3) ^ (b2.length - 1) * (1 - 1 / (3 - 1)) := by
              have := pow_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (b2.length - 1); linarith
            linarith
        | cons a1 b1 =>
          have ha1 : a1 = (0, 0) := by
            by_contra hne
            have hd_nz : d1 ≠ (0, 0) := fun h0 => by rw [h0] at hu1; simp [eisenUnits] at hu1
            have := h1.2.2 0 1 (by simp) (by simp) (by omega) hd_nz hne; omega
          subst ha1
          have hb1_ne : b1 ≠ [] := by
            intro hnil; subst hnil; have := h1.2.1 (List.cons_ne_nil _ _); simp at this
          have h1t : isTauNAF 2 eisenUnits ((0, 0) :: b1) := by
            refine ⟨fun d hd => h1.1 d (List.mem_cons_of_mem _ hd), ?_, ?_⟩
            · intro _; have := h1.2.1 (List.cons_ne_nil _ _); rwa [List.getLast_cons (List.cons_ne_nil _ _)] at this
            · intro i j hi hj hij hni hnj
              have := h1.2.2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hni hnj; omega
          cases t2 with
          | nil =>
            have hlow := isTauNAF_sqrt_lower (by omega : 2 ≤ 2) (by omega : (1 : ℤ) ≤ 1)
              (fun d hd => by have := (eisenUnits_props.1 d hd).1; omega) h1t (List.cons_ne_nil _ _)
            rw [ht_eq, show eisenEval [] = (0, 0) from rfl, show eisenNorm (0, 0) = 0 from rfl] at hlow
            have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            simp only [Int.cast_zero, Real.sqrt_zero, Int.cast_one, Real.sqrt_one, hsq3] at hlow
            have : (0 : ℝ) < (Real.sqrt 3) ^ (((0, 0) :: b1).length - 1) * (1 - 1 / (3 - 1)) := by
              have := pow_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (((0, 0) :: b1).length - 1); linarith
            linarith
          | cons a2 b2 =>
            have h2t : isTauNAF 2 eisenUnits (a2 :: b2) := by
              refine ⟨fun d hd => h2.1 d (List.mem_cons_of_mem _ hd), ?_, ?_⟩
              · intro _; have := h2.2.1 (List.cons_ne_nil _ _); rwa [List.getLast_cons (List.cons_ne_nil _ _)] at this
              · intro i j hi hj hij hni hnj
                have := h2.2.2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hni hnj; omega
            exact ih h1t h2t ht_eq

private def sharpW2Digits : ℕ → List (ℤ × ℤ)
  | 0 => [(1, 0)]
  | m + 1 =>
    -- Build recursively: `α_{m+1} = -1 + 3 * α_m`? Check!
    -- Wait: `(3^(m+1) + 1)/2 = 3 * (3^m + 1)/2 - 1`!
    -- Since `3 = (2, -1) * τ^2`, `3 * α_m = (2, -1) * τ^2 * α_m`, so multiplying every digit of `α_m` by `(2, -1)` and prepending `(-1, 0), (0, 0)` gives `α_{m+1}`!!
    (-1, 0) :: (0, 0) :: (sharpW2Digits m).map (eisenMul (2, -1))

private lemma eisenUnits_mul_rot {u : ℤ × ℤ} (hu : u ∈ eisenUnits) :
    eisenMul (2, -1) u ∈ eisenUnits := by
  revert u hu; decide

private lemma eisenMul_rot_ne_zero {u : ℤ × ℤ} (h : u ≠ (0, 0)) : eisenMul (2, -1) u ≠ (0, 0) := by
  intro heq
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  simp only [eisenMul] at h1 h2
  apply h; ext <;> omega

private lemma eisenEval_map_mul (c : ℤ × ℤ) (ds : List (ℤ × ℤ)) :
    eisenEval (ds.map (eisenMul c)) = eisenMul c (eisenEval ds) := by
  induction ds with
  | nil => simp [eisenEval, eisenMul]
  | cons d t ih =>
    simp only [List.map_cons, eisenEval_cons, ih]
    ext <;> simp [eisenAdd, eisenMul] <;> ring

private lemma sharpW2Digits_props (m : ℕ) :
    isTauNAF 2 eisenUnits (sharpW2Digits m) ∧
    (sharpW2Digits m).length = 2 * m + 1 ∧
    eisenEval (sharpW2Digits m) = (((3 : ℤ) ^ m + 1) / 2, 0) := by
  induction m with
  | zero =>
    refine ⟨⟨by decide, by simp [sharpW2Digits], by intro i j hi hj hij; simp [sharpW2Digits] at hi hj; omega⟩,
      rfl, by decide⟩
  | succ k ih =>
    rcases ih with ⟨hnaf, hlen, hev⟩
    have hmap_naf : isTauNAF 2 eisenUnits ((sharpW2Digits k).map (eisenMul (2, -1))) := by
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩
        rcases hnaf.1 x hx with rfl | hxu
        · left; simp [eisenMul]
        · right; exact eisenUnits_mul_rot hxu
      · intro hne
        have hne' : sharpW2Digits k ≠ [] := fun h => by rw [h] at hne; simp at hne
        rw [List.getLast_map]
        exact eisenMul_rot_ne_zero (hnaf.2.1 hne')
      · intro i j hi hj hij hni hnj
        rw [List.length_map] at hi hj
        rw [List.getElem_map] at hni hnj
        have hxi : (sharpW2Digits k)[i] ≠ (0, 0) := fun h => hni (by rw [h]; simp [eisenMul])
        have hxj : (sharpW2Digits k)[j] ≠ (0, 0) := fun h => hnj (by rw [h]; simp [eisenMul])
        exact hnaf.2.2 i j hi hj hij hxi hxj
    have hmap_ne : (sharpW2Digits k).map (eisenMul (2, -1)) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hlen] at this
    have hcons_naf := isTauNAF_w2_cons_unit (by decide : (-1, 0) ∈ eisenUnits) hmap_naf
    simp only [hmap_ne, ↓reduceIte] at hcons_naf
    refine ⟨hcons_naf, by simp [sharpW2Digits, hlen]; omega, ?_⟩
    simp only [sharpW2Digits, eisenEval_cons, eisenEval_map_mul, hev]
    have hodd : ∃ t : ℤ, (3 : ℤ) ^ k = 2 * t + 1 := by
      have : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide : Odd (3 : ℤ))
      exact this
    rcases hodd with ⟨t, ht⟩
    have hd1 : ((3 : ℤ) ^ k + 1) / 2 = t + 1 := by omega
    have hd2 : ((3 : ℤ) ^ (k + 1) + 1) / 2 = 3 * t + 2 := by
      rw [pow_succ, ht]; omega
    rw [hd1, hd2]
    ext <;> simp [eisenAdd, eisenMul] <;> ring

theorem eisenstein_tau_naf_w2_sharp_minimax_proof :
    (∀ α : ℤ × ℤ, ∃! ds : List (ℤ × ℤ), isTauNAF 2 eisenUnits ds ∧ eisenEval ds = α) ∧
    (∀ α : ℤ × ℤ, α ≠ (0, 0) → ∀ ds, isTauNAF 2 eisenUnits ds → eisenEval ds = α →
      1 ≤ ds.length ∧ (3 : ℤ) ^ (ds.length - 1) < 4 * eisenNorm α ∧
      (ds.length : ℝ) < Real.log (eisenNorm α : ℝ) / Real.log 3 + 1 + Real.log 4 / Real.log 3) ∧
    (∀ m : ℕ, 1 ≤ m → let αm : ℤ × ℤ := (((3 : ℤ) ^ m + 1) / 2, 0)
      ∃ ds, isTauNAF 2 eisenUnits ds ∧ eisenEval ds = αm ∧ ds.length = 2 * m + 1 ∧ 4 * eisenNorm αm = ((3 : ℤ) ^ m + 1) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (1 + Real.log 4 / Real.log 3) - ε <
      ((2 * m + 1 : ℕ) : ℝ) - Real.log (eisenNorm (((3 : ℤ) ^ m + 1) / 2, 0) : ℝ) / Real.log 3) := by
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α
    rcases tau_naf_w2_exists α with ⟨ds, hnaf, hev⟩
    exact ⟨ds, ⟨hnaf, hev⟩, fun ds' ⟨hnaf', hev'⟩ => tau_naf_w2_unique hnaf' hnaf (hev'.trans hev.symm)⟩
  · intro α hα ds hnaf hev
    have hne : ds ≠ [] := fun hnil => hα (by rw [← hev, hnil]; rfl)
    have hlen1 : 1 ≤ ds.length := List.length_pos_of_ne_nil hne
    have hlow := isTauNAF_sqrt_lower (by omega : 2 ≤ 2) (by omega : (1 : ℤ) ≤ 1)
      (fun d hd => by have := (eisenUnits_props.1 d hd).1; omega) hnaf hne
    rw [hev] at hlow
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [Int.cast_one, Real.sqrt_one, hsq3] at hlow
    have hlow' : (Real.sqrt 3) ^ (ds.length - 1) / 2 < Real.sqrt (eisenNorm α : ℝ) := by linarith
    have hsq_lt : ((Real.sqrt 3) ^ (ds.length - 1) / 2) ^ 2 < (Real.sqrt (eisenNorm α : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlow' (by positivity) (by norm_num)
    have hnorm_nn : (0 : ℝ) ≤ (eisenNorm α : ℝ) := by exact_mod_cast eisenNorm_nonneg α
    rw [Real.sq_sqrt hnorm_nn, div_pow, ← pow_mul, mul_comm, pow_mul, hsq3] at hsq_lt
    have hint : (3 : ℤ) ^ (ds.length - 1) < 4 * eisenNorm α := by
      have : ((3 : ℝ) ^ (ds.length - 1)) < 4 * (eisenNorm α : ℝ) := by linarith
      exact_mod_cast this
    have hlog_lt : Real.log ((3 : ℝ) ^ (ds.length - 1)) < Real.log (4 * (eisenNorm α : ℝ)) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hint)
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (by exact_mod_cast eisenNorm_pos_of_ne_zero hα))] at hlog_lt
    have hreal : (ds.length : ℝ) < Real.log (eisenNorm α : ℝ) / Real.log 3 + 1 + Real.log 4 / Real.log 3 := by
      have hsub : ((ds.length - 1 : ℕ) : ℝ) = (ds.length : ℝ) - 1 := by
        rw [Nat.cast_sub hlen1, Nat.cast_one]
      rw [hsub] at hlog_lt
      have hdiv := (lt_div_iff₀ hlog3).mpr (by linarith : ((ds.length : ℝ) - 1) * Real.log 3 < Real.log (eisenNorm α : ℝ) + Real.log 4)
      rw [add_div] at hdiv; linarith
    exact ⟨hlen1, hint, hreal⟩
  · intro m _
    rcases sharpW2Digits_props m with ⟨hnaf, hlen, hev⟩
    refine ⟨sharpW2Digits m, hnaf, hev, hlen, ?_⟩
    have hodd : Odd ((3 : ℤ) ^ m) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases hodd with ⟨t, ht⟩
    have hdiv : ((3 : ℤ) ^ m + 1) / 2 = t + 1 := by omega
    rw [hdiv]; simp only [eisenNorm, ht]; ring
  · intro ε hε
    -- `log_3 (N α_m) = 2m - log_3 4 + 2 * log_3 (1 + 3^{-m})`
    -- Using `log(1 + x) ≤ x`, `2 * log_3 (1 + 3^{-m}) ≤ 2 / (3^m * log 3) < ε` for `3^m > 2 / (ε * log 3)`
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / (ε * Real.log 3))
    refine ⟨M + 1, fun m hm => ?_⟩
    have hodd : Odd ((3 : ℤ) ^ m) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases hodd with ⟨t, ht⟩
    have hdiv : ((3 : ℤ) ^ m + 1) / 2 = t + 1 := by omega
    have h4N : (4 : ℝ) * (eisenNorm (((3 : ℤ) ^ m + 1) / 2, 0) : ℝ) = ((3 : ℝ) ^ m + 1) ^ 2 := by
      have hi : 4 * eisenNorm (((3 : ℤ) ^ m + 1) / 2, 0) = ((3 : ℤ) ^ m + 1) ^ 2 := by
        rw [hdiv]; simp only [eisenNorm, ht]; ring
      exact_mod_cast hi
    have hN_eq : (eisenNorm (((3 : ℤ) ^ m + 1) / 2, 0) : ℝ) =
        ((3 : ℝ) ^ m) ^ 2 * (1 + 1 / (3 : ℝ) ^ m) ^ 2 / 4 := by
      have h3p : (3 : ℝ) ^ m ≠ 0 := by positivity
      have : ((3 : ℝ) ^ m + 1) ^ 2 = ((3 : ℝ) ^ m) ^ 2 * (1 + 1 / (3 : ℝ) ^ m) ^ 2 := by
        field_simp [h3p]
      linarith
    have hlogN : Real.log (eisenNorm (((3 : ℤ) ^ m + 1) / 2, 0) : ℝ) =
        2 * (m : ℝ) * Real.log 3 + 2 * Real.log (1 + 1 / (3 : ℝ) ^ m) - Real.log 4 := by
      rw [hN_eq, Real.log_div (by positivity) (by norm_num),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    have hlog1 : Real.log (1 + 1 / (3 : ℝ) ^ m) ≤ 1 / (3 : ℝ) ^ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 : ℝ) ^ m)
      linarith
    have h3m_gt : (m : ℝ) < (3 : ℝ) ^ m := by
      have : m < 3 ^ m := Nat.lt_pow_self (by norm_num : 1 < 3)
      exact_mod_cast this
    have h3m_big : 2 / (ε * Real.log 3) < (3 : ℝ) ^ m := by
      have hMm : (M : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : M < m)
      linarith
    have hsmall : 2 * Real.log (1 + 1 / (3 : ℝ) ^ m) / Real.log 3 < ε := by
      rw [div_lt_iff₀ hlog3]
      have h1 : 2 / (3 : ℝ) ^ m < ε * Real.log 3 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)]
        have := (div_lt_iff₀ (mul_pos hε hlog3)).mp h3m_big
        linarith
      have h2 : 2 * Real.log (1 + 1 / (3 : ℝ) ^ m) ≤ 2 / (3 : ℝ) ^ m := by
        have := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 2)
        have hmul : 2 * (1 / (3 : ℝ) ^ m) = 2 / (3 : ℝ) ^ m := by ring
        linarith
      linarith
    rw [hlogN]
    push_cast
    have hfrac : (2 * (m : ℝ) * Real.log 3 + 2 * Real.log (1 + 1 / (3 : ℝ) ^ m) - Real.log 4) / Real.log 3 =
        2 * (m : ℝ) + 2 * Real.log (1 + 1 / (3 : ℝ) ^ m) / Real.log 3 - Real.log 4 / Real.log 3 := by
      field_simp [ne_of_gt hlog3]
    rw [hfrac]
    linarith

/-! ## Theorem 7: Width-3 Eisenstein `τ`-NAF -/

private lemma eisenC3_props :
    eisenC3.length = 18 ∧ eisenC3.Nodup ∧
    (∀ d ∈ eisenC3, (eisenNorm d = 1 ∨ eisenNorm d = 4 ∨ eisenNorm d = 7) ∧ ¬(3 ∣ d.1)) ∧
    (∀ d1 ∈ eisenC3, ∀ d2 ∈ eisenC3, (d1.1 - d2.1) % 9 = 0 → (d1.2 - d2.2) % 3 = 0 → d1 = d2) := by
  decide

private lemma eisenC3_class_exists (r1 : Fin 9) (r2 : Fin 3) (hr : r1.val % 3 ≠ 0) :
    ∃ d ∈ eisenC3, ((r1.val : ℤ) - d.1) % 9 = 0 ∧ ((r2.val : ℤ) - d.2) % 3 = 0 := by
  revert r1 r2 hr; decide

private lemma eisenC3_class (a b : ℤ) (ha : ¬(3 ∣ a)) :
    ∃! d, d ∈ eisenC3 ∧ (a - d.1) % 9 = 0 ∧ (b - d.2) % 3 = 0 := by
  have h1 : 0 ≤ a % 9 ∧ a % 9 < 9 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have h2 : 0 ≤ b % 3 ∧ b % 3 < 3 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  set r1 : Fin 9 := ⟨(a % 9).toNat, by omega⟩
  set r2 : Fin 3 := ⟨(b % 3).toNat, by omega⟩
  have hr : r1.val % 3 ≠ 0 := by simp only [r1]; omega
  rcases eisenC3_class_exists r1 r2 hr with ⟨d, hd, hm1, hm2⟩
  refine ⟨d, ⟨hd, ?_, ?_⟩, ?_⟩
  · have : (r1.val : ℤ) = a % 9 := by simp only [r1]; omega
    rw [this] at hm1; omega
  · have : (r2.val : ℤ) = b % 3 := by simp only [r2]; omega
    rw [this] at hm2; omega
  · rintro d' ⟨hd', hm1', hm2'⟩
    have hd1 : (d'.1 - d.1) % 9 = 0 := by
      have : d'.1 - d.1 = (a - d.1) - (a - d'.1) := by ring
      have h1' : (a - d.1) % 9 = 0 := by
        have : (r1.val : ℤ) = a % 9 := by simp only [r1]; omega
        rw [this] at hm1; omega
      rw [this, Int.sub_emod, h1', hm1']; simp
    have hd2 : (d'.2 - d.2) % 3 = 0 := by
      have : d'.2 - d.2 = (b - d.2) - (b - d'.2) := by ring
      have h2' : (b - d.2) % 3 = 0 := by
        have : (r2.val : ℤ) = b % 3 := by simp only [r2]; omega
        rw [this] at hm2; omega
      rw [this, Int.sub_emod, h2', hm2']; simp
    exact eisenC3_props.2.2.2 d' hd' d hd hd1 hd2

private lemma isTauNAF_w3_cons_digit {d : ℤ × ℤ} (hd : d ∈ eisenC3) {ds : List (ℤ × ℤ)}
    (h : isTauNAF 3 eisenC3 ds) :
    isTauNAF 3 eisenC3 (if ds = [] then [d] else d :: (0, 0) :: (0, 0) :: ds) := by
  have hd_nz : d ≠ (0, 0) := fun h0 => by
    have := (eisenC3_props.2.2.1 d hd).2; rw [h0] at this; exact this ⟨0, by ring⟩
  split_ifs with hnil
  · refine ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact Or.inr hd, fun _ => by simpa, ?_⟩
    intro i j hi hj hij; simp at hi hj; omega
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact Or.inr hd
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx2 with rfl | hx3
          · exact Or.inl rfl
          · exact h.1 x hx3
    · intro _
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_cons hnil]
      exact h.2.1 hnil
    · intro i j hi hj hij hni hnj
      cases i with
      | zero =>
        rcases j with _ | _ | _ | j'
        · omega
        · simp at hnj
        · simp at hnj
        · omega
      | succ i1 =>
        rcases i1 with _ | _ | i''
        · simp at hni
        · simp at hni
        · rcases j with _ | _ | _ | j''
          · omega
          · omega
          · omega
          · simp only [List.getElem_cons_succ] at hni hnj
            have := h.2.2 i'' j'' (by simpa using hi) (by simpa using hj) (by omega) hni hnj
            omega

private lemma tau_naf_w3_exists (α : ℤ × ℤ) :
    ∃ ds : List (ℤ × ℤ), isTauNAF 3 eisenC3 ds ∧ eisenEval ds = α := by
  suffices h : ∀ (N : ℕ) (x : ℤ × ℤ), eisenNorm x ≤ (N : ℤ) →
      ∃ ds : List (ℤ × ℤ), isTauNAF 3 eisenC3 ds ∧ eisenEval ds = x from
    h (eisenNorm α).toNat α (by have := eisenNorm_nonneg α; omega)
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hxN
    by_cases hx0 : x = (0, 0)
    · refine ⟨[], ⟨by simp, by simp, by simp⟩, by simp [eisenEval, hx0]⟩
    · have hxpos : 1 ≤ eisenNorm x := eisenNorm_pos_of_ne_zero hx0
      by_cases h3 : 3 ∣ x.1
      · set q := eisenDivTau x
        have hqnorm : 3 * eisenNorm q = eisenNorm x := eisenNorm_divTau h3
        have hqnn := eisenNorm_nonneg q
        have hqlt : (eisenNorm q).toNat < N := by omega
        rcases ih (eisenNorm q).toNat hqlt q (by omega) with ⟨ds, hnaf, hev⟩
        have hds_ne : ds ≠ [] := by
          intro hnil; rw [hnil] at hev; simp [eisenEval] at hev
          have : eisenNorm q = 0 := by rw [← hev]; rfl
          omega
        refine ⟨(0, 0) :: ds, isTauNAF_cons_zero hnaf hds_ne, ?_⟩
        rw [eisenEval_cons, hev, eisenDivTau_mul h3]; ext <;> simp [eisenAdd]
      · rcases (eisenC3_class x.1 x.2 h3).exists with ⟨d, hd, hm1, hm2⟩
        have hdN : eisenNorm d ≤ 7 := by
          rcases (eisenC3_props.2.2.1 d hd).1 with h1 | h4 | h7 <;> omega
        set diff := eisenSub x d
        have hdvd1 : 9 ∣ diff.1 := Int.dvd_of_emod_eq_zero hm1
        have hdvd2 : 3 ∣ diff.2 := Int.dvd_of_emod_eq_zero hm2
        set β := eisenDivTau3 diff
        have hβnorm : 27 * eisenNorm β = eisenNorm diff := eisenNorm_divTau3 hdvd1 hdvd2
        have hpara := eisenNorm_parallelogram x d
        have hadd_nn := eisenNorm_nonneg (eisenAdd x d)
        have hβnn := eisenNorm_nonneg β
        have hβlt : (eisenNorm β).toNat < N := by
          -- 27 * N(β) ≤ 2 * N(x) + 14 < 27 * N(x) for all N(x) ≥ 1!
          have : 27 * eisenNorm β ≤ 2 * eisenNorm x + 14 := by linarith
          omega
        rcases ih (eisenNorm β).toNat hβlt β (by omega) with ⟨ds, hnaf, hev⟩
        refine ⟨if ds = [] then [d] else d :: (0, 0) :: (0, 0) :: ds, isTauNAF_w3_cons_digit hd hnaf, ?_⟩
        have hre : eisenAdd d (eisenMul β (-9, 6)) = x := by
          rw [eisenDivTau3_mul hdvd1 hdvd2]; ext <;> simp [eisenAdd, diff, eisenSub]
        split_ifs with hnil
        · rw [hnil] at hev; simp [eisenEval] at hev
          have hβ0 : β = (0, 0) := hev.symm
          rw [hβ0, eisenMul_zero_left] at hre
          simpa [eisenEval, eisenAdd] using hre
        · rw [eisenEval_cons, eisenEval_cons, eisenEval_cons, hev]
          have h3step : eisenAdd d (eisenMul (eisenAdd (0, 0) (eisenMul (eisenAdd (0, 0) (eisenMul β (0, 1))) (0, 1))) (0, 1)) =
              eisenAdd d (eisenMul β (-9, 6)) := by
            ext <;> simp [eisenAdd, eisenMul] <;> ring
          rw [h3step, hre]

private lemma w3_const_pos : (0 : ℝ) < 1 - Real.sqrt 7 / (3 * Real.sqrt 3 - 1) ∧
    (1 : ℝ) / 8 < (1 - Real.sqrt 7 / (3 * Real.sqrt 3 - 1)) ^ 2 := by
  have h3_lo : (519 : ℝ) / 100 < 3 * Real.sqrt 3 := by
    have : ((519 : ℝ) / 100) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h7_hi : Real.sqrt 7 < (265 : ℝ) / 100 := by
    have : (Real.sqrt 7) ^ 2 < ((265 : ℝ) / 100) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 7]
  have hden : (419 : ℝ) / 100 < 3 * Real.sqrt 3 - 1 := by linarith
  have hfrac : Real.sqrt 7 / (3 * Real.sqrt 3 - 1) < (265 : ℝ) / 419 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hgt : (154 : ℝ) / 419 < 1 - Real.sqrt 7 / (3 * Real.sqrt 3 - 1) := by linarith
  refine ⟨by linarith, ?_⟩
  nlinarith

private lemma tau_naf_w3_ne_zero {ds : List (ℤ × ℤ)} (h : isTauNAF 3 eisenC3 ds) (hne : ds ≠ []) :
    eisenEval ds ≠ (0, 0) := by
  intro hev
  have hlow := isTauNAF_sqrt_lower (by omega : 2 ≤ 3) (by omega : (1 : ℤ) ≤ 7)
    (fun d hd => by rcases (eisenC3_props.2.2.1 d hd).1 with h1 | h4 | h7 <;> omega) h hne
  rw [hev, show eisenNorm (0, 0) = 0 from rfl] at hlow
  have h3p : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [h3p] at hlow
  simp only [Int.cast_zero, Real.sqrt_zero, Int.cast_ofNat] at hlow
  have hpos : (0 : ℝ) < (Real.sqrt 3) ^ (ds.length - 1) * (1 - Real.sqrt 7 / (3 * Real.sqrt 3 - 1)) :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _) w3_const_pos.1
  linarith

private lemma tau_naf_w3_unique {ds1 ds2 : List (ℤ × ℤ)}
    (h1 : isTauNAF 3 eisenC3 ds1) (h2 : isTauNAF 3 eisenC3 ds2)
    (heq : eisenEval ds1 = eisenEval ds2) : ds1 = ds2 := by
  induction ds1 generalizing ds2 with
  | nil =>
    by_contra hne; exact tau_naf_w3_ne_zero h2 (Ne.symm hne) heq.symm
  | cons d1 t1 ih =>
    cases ds2 with
    | nil => exact absurd heq (tau_naf_w3_ne_zero h1 (List.cons_ne_nil _ _))
    | cons d2 t2 =>
      have hmod_eval : ∀ d t, (eisenEval (d :: t)).1 % 3 = d.1 % 3 := fun d t => by
        simp [eisenEval]
      have hfst : d1.1 % 3 = d2.1 % 3 := by rw [← hmod_eval d1 t1, ← hmod_eval d2 t2, heq]
      rcases h1.1 d1 List.mem_cons_self with rfl | hc1 <;>
      rcases h2.1 d2 List.mem_cons_self with rfl | hc2
      · congr 1
        apply ih (isTauNAF_tail_of_zero h1) (isTauNAF_tail_of_zero h2)
        apply eisenMul_tau_inj
        have := heq; simp only [eisenEval_cons, eisenAdd, zero_add] at this; exact this
      · exfalso; have := (eisenC3_props.2.2.1 d2 hc2).2; omega
      · exfalso; have := (eisenC3_props.2.2.1 d1 hc1).2; omega
      · have hmod93 : ∀ (d : ℤ × ℤ) (t : List (ℤ × ℤ)),
            isTauNAF 3 eisenC3 (d :: t) → d ∈ eisenC3 →
            (eisenEval (d :: t)).1 % 9 = d.1 % 9 ∧ (eisenEval (d :: t)).2 % 3 = d.2 % 3 := by
          intro d t hnaf hc
          have hd_nz : d ≠ (0, 0) := fun h0 => by
            have := (eisenC3_props.2.2.1 d hc).2; rw [h0] at this; exact this ⟨0, by ring⟩
          cases t with
          | nil => simp [eisenEval]
          | cons a1 r1 =>
            have ha1 : a1 = (0, 0) := by
              by_contra hne; have := hnaf.2.2 0 1 (by simp) (by simp) (by omega) hd_nz hne; omega
            subst ha1
            cases r1 with
            | nil => simp [eisenEval]
            | cons a2 r2 =>
              have ha2 : a2 = (0, 0) := by
                by_contra hne; have := hnaf.2.2 0 2 (by simp) (by simp) (by omega) hd_nz hne; omega
              subst ha2
              simp only [eisenEval]; omega
        have hm1 := hmod93 d1 t1 h1 hc1
        have hm2 := hmod93 d2 t2 h2 hc2
        have hd_eq : d1 = d2 := eisenC3_props.2.2.2 d1 hc1 d2 hc2
          (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
        subst hd_eq
        congr 1
        have ht_eq : eisenEval t1 = eisenEval t2 := by
          apply eisenMul_tau_inj
          have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq
          simp only [eisenEval_cons, eisenAdd] at h1' h2'
          ext <;> linarith
        have htail_naf : ∀ (d : ℤ × ℤ) (t : List (ℤ × ℤ)), isTauNAF 3 eisenC3 (d :: t) → isTauNAF 3 eisenC3 t := by
          intro d t hnaf
          refine ⟨fun x hx => hnaf.1 x (List.mem_cons_of_mem _ hx), ?_, ?_⟩
          · intro hne; have := hnaf.2.1 (List.cons_ne_nil _ _); rwa [List.getLast_cons hne] at this
          · intro i j hi hj hij hni hnj
            have := hnaf.2.2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hni hnj; omega
        exact ih (htail_naf d1 t1 h1) (htail_naf d1 t2 h2) ht_eq

private def familyW3Digits : ℕ → List (ℤ × ℤ)
  | 0 => [(1, 0)]
  | m + 1 =>
    (-1, -1) :: (0, 0) :: (0, 0) :: (-4, 3) :: (0, 0) :: (0, 0) ::
      (familyW3Digits m).map (eisenMul (-1, 0))

private lemma eisenC3_neg {d : ℤ × ℤ} (hd : d ∈ eisenC3) : eisenMul (-1, 0) d ∈ eisenC3 := by
  revert d hd; decide

private lemma familyW3Digits_props (m : ℕ) :
    isTauNAF 3 eisenC3 (familyW3Digits m) ∧
    (familyW3Digits m).length = 6 * m + 1 ∧
    eisenEval (familyW3Digits m) = ((27 : ℤ) ^ m - 19 * (((27 : ℤ) ^ m - 1) / 26), 2 * (((27 : ℤ) ^ m - 1) / 26)) := by
  induction m with
  | zero =>
    refine ⟨⟨by decide, by simp [familyW3Digits], by intro i j hi hj hij; simp [familyW3Digits] at hi hj; omega⟩,
      rfl, by decide⟩
  | succ k ih =>
    rcases ih with ⟨hnaf, hlen, hev⟩
    have hmap_naf : isTauNAF 3 eisenC3 ((familyW3Digits k).map (eisenMul (-1, 0))) := by
      refine ⟨?_, ?_, ?_⟩
      · intro d hd; rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩
        rcases hnaf.1 x hx with rfl | hxc
        · left; simp [eisenMul]
        · right; exact eisenC3_neg hxc
      · intro hne
        have hne' : familyW3Digits k ≠ [] := fun h => by rw [h] at hne; simp at hne
        rw [List.getLast_map]
        intro h0; apply hnaf.2.1 hne'
        have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
        simp only [eisenMul] at h1 h2; ext <;> omega
      · intro i j hi hj hij hni hnj
        rw [List.length_map] at hi hj; rw [List.getElem_map] at hni hnj
        have hxi : (familyW3Digits k)[i] ≠ (0, 0) := fun h => hni (by rw [h]; simp [eisenMul])
        have hxj : (familyW3Digits k)[j] ≠ (0, 0) := fun h => hnj (by rw [h]; simp [eisenMul])
        exact hnaf.2.2 i j hi hj hij hxi hxj
    have hmap_ne : (familyW3Digits k).map (eisenMul (-1, 0)) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hlen] at this
    have hstep1 := isTauNAF_w3_cons_digit (by decide : (-4, 3) ∈ eisenC3) hmap_naf
    simp only [hmap_ne, ↓reduceIte] at hstep1
    have hstep2 := isTauNAF_w3_cons_digit (by decide : (-1, -1) ∈ eisenC3) hstep1
    simp only [List.cons_ne_nil, ↓reduceIte] at hstep2
    refine ⟨hstep2, by simp [familyW3Digits, hlen]; omega, ?_⟩
    simp only [familyW3Digits, eisenEval_cons, eisenEval_map_mul, hev]
    have hdvd : (26 : ℤ) ∣ (27 : ℤ) ^ k - 1 := by
      have : ((27 : ℤ) ^ k) ≡ (1 : ℤ) ^ k [ZMOD 26] := Int.ModEq.pow k (by decide : (27 : ℤ) ≡ 1 [ZMOD 26])
      rw [one_pow] at this
      exact Int.modEq_iff_dvd.mp this.symm
    rcases hdvd with ⟨q, hq⟩
    have hc1 : ((27 : ℤ) ^ k - 1) / 26 = q := by omega
    have hc2 : ((27 : ℤ) ^ (k + 1) - 1) / 26 = 27 * q + 1 := by
      have : (27 : ℤ) ^ (k + 1) - 1 = 26 * (27 * q + 1) := by rw [pow_succ]; linarith
      omega
    rw [hc1, hc2, pow_succ]
    ext <;> simp [eisenAdd, eisenMul] <;> ring

theorem eisenstein_tau_naf_w3_existence_and_bound_proof :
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
        (271 : ℝ) / 100 < (ds.length : ℝ) - Real.log (eisenNorm βm : ℝ) / Real.log 3) := by
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨eisen_dvd_tau3_iff', eisenC3_props.1, eisenC3_props.2.1, fun d hd => (eisenC3_props.2.2.1 d hd).1,
    eisenC3_class, ?_, ?_, ?_⟩
  · intro α
    rcases tau_naf_w3_exists α with ⟨ds, hnaf, hev⟩
    exact ⟨ds, ⟨hnaf, hev⟩, fun ds' ⟨hnaf', hev'⟩ => tau_naf_w3_unique hnaf' hnaf (hev'.trans hev.symm)⟩
  · intro α hα ds hnaf hev
    have hne : ds ≠ [] := fun hnil => hα (by rw [← hev, hnil]; rfl)
    have hlen1 : 1 ≤ ds.length := List.length_pos_of_ne_nil hne
    have hlow := isTauNAF_sqrt_lower (by omega : 2 ≤ 3) (by omega : (1 : ℤ) ≤ 7)
      (fun d hd => by rcases (eisenC3_props.2.2.1 d hd).1 with h1 | h4 | h7 <;> omega) hnaf hne
    rw [hev] at hlow
    have h3p : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [h3p] at hlow
    simp only [Int.cast_ofNat] at hlow
    set c := 1 - Real.sqrt 7 / (3 * Real.sqrt 3 - 1)
    have hc_pos : 0 < c := w3_const_pos.1
    have hc_sq : (1 : ℝ) / 8 < c ^ 2 := w3_const_pos.2
    have hsq_lt : ((Real.sqrt 3) ^ (ds.length - 1) * c) ^ 2 < (Real.sqrt (eisenNorm α : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlow (by positivity) (by norm_num)
    have hnorm_nn : (0 : ℝ) ≤ (eisenNorm α : ℝ) := by exact_mod_cast eisenNorm_nonneg α
    rw [Real.sq_sqrt hnorm_nn, mul_pow, ← pow_mul, mul_comm (ds.length - 1) 2, pow_mul, Real.sq_sqrt (by norm_num)] at hsq_lt
    have hint : (3 : ℤ) ^ (ds.length - 1) < 8 * eisenNorm α := by
      have : (3 : ℝ) ^ (ds.length - 1) / 8 < (eisenNorm α : ℝ) := by
        have h1 : (3 : ℝ) ^ (ds.length - 1) * (1 / 8) < (3 : ℝ) ^ (ds.length - 1) * c ^ 2 :=
          mul_lt_mul_of_pos_left hc_sq (by positivity)
        linarith
      have : ((3 : ℝ) ^ (ds.length - 1)) < 8 * (eisenNorm α : ℝ) := by linarith
      exact_mod_cast this
    have hlog_lt : Real.log ((3 : ℝ) ^ (ds.length - 1) * c ^ 2) < Real.log (eisenNorm α : ℝ) :=
      Real.log_lt_log (by positivity) hsq_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_lt
    have hreal : (ds.length : ℝ) < Real.log (eisenNorm α : ℝ) / Real.log 3 + 1 - 2 * Real.log c / Real.log 3 := by
      have hsub : ((ds.length - 1 : ℕ) : ℝ) = (ds.length : ℝ) - 1 := by
        rw [Nat.cast_sub hlen1, Nat.cast_one]
      rw [hsub, Nat.cast_ofNat] at hlog_lt
      have hdiv := (lt_div_iff₀ hlog3).mpr (by linarith :
        ((ds.length : ℝ) - 1) * Real.log 3 < Real.log (eisenNorm α : ℝ) - 2 * Real.log c)
      rw [sub_div] at hdiv; linarith
    exact ⟨hlen1, hint, hreal⟩
  · intro m hm
    rcases familyW3Digits_props m with ⟨hnaf, hlen, hev⟩
    set c : ℤ := ((27 : ℤ) ^ m - 1) / 26
    set βm : ℤ × ℤ := ((27 : ℤ) ^ m - 19 * c, 2 * c)
    refine ⟨familyW3Digits m, hnaf, hev, hlen, ?_⟩
    have hdvd : (26 : ℤ) ∣ (27 : ℤ) ^ m - 1 := by
      have : ((27 : ℤ) ^ m) ≡ (1 : ℤ) ^ m [ZMOD 26] := Int.ModEq.pow m (by decide : (27 : ℤ) ≡ 1 [ZMOD 26])
      rw [one_pow] at this; exact Int.modEq_iff_dvd.mp this.symm
    have h26c : 26 * c = (27 : ℤ) ^ m - 1 := Int.mul_ediv_cancel' hdvd
    set X : ℤ := (27 : ℤ) ^ m
    have hX_ge : 19683 ≤ X := by
      have : (27 : ℤ) ^ 3 ≤ (27 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      linarith
    have h676 : 676 * eisenNorm βm = 103 * X ^ 2 + 314 * X + 259 := by
      have : 676 * eisenNorm βm = (26 * βm.1) ^ 2 + 3 * (26 * βm.1) * (26 * βm.2) + 3 * (26 * βm.2) ^ 2 := by
        simp only [eisenNorm]; ring
      rw [this]
      have hb1 : 26 * βm.1 = 7 * X + 19 := by simp only [βm, X]; linarith
      have hb2 : 26 * βm.2 = 2 * X - 2 := by simp only [βm, X]; linarith
      rw [hb1, hb2]; ring
    have hN_lt : 655 * eisenNorm βm < 100 * X ^ 2 := by
      -- 676 * 100 = 67600, 655 * 103 = 67465, diff = 135 * X^2 > 655 * (314*X + 259) since X ≥ 19683!
      have : 655 * (103 * X ^ 2 + 314 * X + 259) < 676 * (100 * X ^ 2) := by nlinarith
      linarith
    have hN_pos : 0 < eisenNorm βm := by nlinarith
    -- Show `3^171 < (655 / 100)^100` => `(171 / 100) * log 3 < log (655 / 100)`
    have hpow_int : (3 : ℝ) ^ 171 < ((655 : ℝ) / 100) ^ 100 := by norm_num
    have hlog_const : (171 : ℝ) * Real.log 3 < 100 * Real.log ((655 : ℝ) / 100) := by
      have := Real.log_lt_log (by positivity) hpow_int
      rwa [Real.log_pow, Real.log_pow] at this
    have hX_real : (X : ℝ) = (3 : ℝ) ^ (3 * m) := by
      simp only [X]; push_cast
      rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, ← pow_mul]
    have hN_real : (eisenNorm βm : ℝ) * ((655 : ℝ) / 100) < (3 : ℝ) ^ (6 * m) := by
      have h1 : (655 : ℝ) * (eisenNorm βm : ℝ) < 100 * (X : ℝ) ^ 2 := by exact_mod_cast hN_lt
      rw [hX_real, ← pow_mul, show 3 * m * 2 = 6 * m by ring] at h1
      linarith
    have hlogN : Real.log (eisenNorm βm : ℝ) + Real.log ((655 : ℝ) / 100) < (6 * m : ℕ) * Real.log 3 := by
      have h1 := Real.log_lt_log (by positivity) hN_real
      rwa [Real.log_mul (by exact_mod_cast (ne_of_gt hN_pos)) (by norm_num), Real.log_pow] at h1
    rw [hlen]
    have hgoal : Real.log (eisenNorm βm : ℝ) < ((6 * m + 1 : ℕ) - (271 : ℝ) / 100) * Real.log 3 := by
      push_cast at hlogN ⊢; linarith
    have hdiv := (div_lt_iff₀ hlog3).mpr hgoal
    linarith

/-! ## Theorem 8: Constant-Time `TWREG` Base-`τ³` Recoding & Guaranteed `54 + 1` Fixed Length -/

private lemma eisenDReg_basic :
    eisenDReg.length = 36 ∧ eisenDReg.Nodup ∧ (∀ d ∈ eisenDReg, eisenNorm d ≤ 19) := by
  decide

private def dregPair (r1 r2 : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match r1, r2 with
  | 1, 0 => ((1, 0), (-8, 3))
  | 1, 1 => ((1, 1), (1, -2))
  | 1, 2 => ((1, 2), (1, -1))
  | 2, 0 => ((2, 0), (-7, 3))
  | 2, 1 => ((2, 1), (2, -2))
  | 2, 2 => ((-7, 5), (2, -1))
  | 4, 0 => ((4, -3), (-5, 3))
  | 4, 1 => ((-5, 4), (4, -2))
  | 4, 2 => ((-5, 2), (4, -1))
  | 5, 0 => ((-4, 3), (5, -3))
  | 5, 1 => ((5, -2), (-4, 1))
  | 5, 2 => ((-4, 2), (5, -4))
  | 7, 0 => ((-2, 0), (7, -3))
  | 7, 1 => ((7, -5), (-2, 1))
  | 7, 2 => ((-2, -1), (-2, 2))
  | 8, 0 => ((-1, 0), (8, -3))
  | 8, 1 => ((-1, -2), (-1, 1))
  | 8, 2 => ((-1, -1), (-1, 2))
  | _, _ => ((1, 0), (-1, 0))

private lemma eisenDReg_pairs_fin (r1 : Fin 9) (r2 : Fin 3) (hr : r1.val % 3 ≠ 0) :
    ∃ d1 ∈ eisenDReg, ∃ d2 ∈ eisenDReg, d1 ≠ d2 ∧
      (∀ d ∈ eisenDReg, (((r1.val : ℤ) - d.1) % 9 = 0 ∧ ((r2.val : ℤ) - d.2) % 3 = 0) ↔ (d = d1 ∨ d = d2)) ∧
      ¬(3 ∣ (eisenDivTau3 (d1.1 - d2.1, d1.2 - d2.2)).1) := by
  let p := dregPair r1.val r2.val
  refine ⟨p.1, ?_, p.2, ?_, ?_, ?_, ?_⟩
  · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd rfl hr | decide
  · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd rfl hr | decide
  · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd rfl hr | decide
  · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd rfl hr | decide
  · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd rfl hr | decide

private lemma eisenDReg_pairs (a b : ℤ) (ha : ¬(3 ∣ a)) :
    ∃ d1 d2 : ℤ × ℤ, d1 ∈ eisenDReg ∧ d2 ∈ eisenDReg ∧ d1 ≠ d2 ∧
      (∀ d ∈ eisenDReg, ((a - d.1) % 9 = 0 ∧ (b - d.2) % 3 = 0) ↔ (d = d1 ∨ d = d2)) ∧
      ¬(3 ∣ (eisenDivTau3 (d1.1 - d2.1, d1.2 - d2.2)).1) := by
  have h1 : 0 ≤ a % 9 ∧ a % 9 < 9 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have h2 : 0 ≤ b % 3 ∧ b % 3 < 3 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  set r1 : Fin 9 := ⟨(a % 9).toNat, by omega⟩
  set r2 : Fin 3 := ⟨(b % 3).toNat, by omega⟩
  have hr : r1.val % 3 ≠ 0 := by simp only [r1]; omega
  rcases eisenDReg_pairs_fin r1 r2 hr with ⟨d1, hd1, d2, hd2, hne, hiff, hnd⟩
  refine ⟨d1, d2, hd1, hd2, hne, ?_, hnd⟩
  intro d hd
  have hmod1 : (a - d.1) % 9 = 0 ↔ ((r1.val : ℤ) - d.1) % 9 = 0 := by
    have : (r1.val : ℤ) = a % 9 := by simp only [r1]; omega
    rw [this]; omega
  have hmod2 : (b - d.2) % 3 = 0 ↔ ((r2.val : ℤ) - d.2) % 3 = 0 := by
    have : (r2.val : ℤ) = b % 3 := by simp only [r2]; omega
    rw [this]; omega
  rw [hmod1, hmod2]; exact hiff d hd

private lemma eisenDivTau3_sub_lin {x y : ℤ × ℤ} (hx1 : 9 ∣ x.1) (hx2 : 3 ∣ x.2)
    (hy1 : 9 ∣ y.1) (hy2 : 3 ∣ y.2) :
    eisenDivTau3 (x.1 - y.1, x.2 - y.2) = eisenSub (eisenDivTau3 x) (eisenDivTau3 y) := by
  have hsub1 : 9 ∣ (x.1 - y.1, x.2 - y.2).1 := dvd_sub hx1 hy1
  have hsub2 : 3 ∣ (x.1 - y.1, x.2 - y.2).2 := dvd_sub hx2 hy2
  have h1 := eisenDivTau3_mul hsub1 hsub2
  have h2 : eisenMul (eisenSub (eisenDivTau3 x) (eisenDivTau3 y)) (-9, 6) = (x.1 - y.1, x.2 - y.2) := by
    have hx := eisenDivTau3_mul hx1 hx2
    have hy := eisenDivTau3_mul hy1 hy2
    have hxf := congrArg Prod.fst hx; have hxs := congrArg Prod.snd hx
    have hyf := congrArg Prod.fst hy; have hys := congrArg Prod.snd hy
    simp only [eisenMul] at hxf hxs hyf hys
    ext <;> simp only [eisenMul, eisenSub] <;> linarith
  have heq : eisenMul (eisenDivTau3 (x.1 - y.1, x.2 - y.2)) (-9, 6) =
      eisenMul (eisenSub (eisenDivTau3 x) (eisenDivTau3 y)) (-9, 6) := h1.trans h2.symm
  have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
  simp only [eisenMul] at hf hs
  ext <;> omega

private lemma twregStep_props {α : ℤ × ℤ} (hα : ¬(3 ∣ α.1)) :
    twregDigit α ∈ eisenDReg ∧
    ¬(3 ∣ (twregStep α).1) ∧
    α = eisenAdd (twregDigit α) (eisenMul (twregStep α) (-9, 6)) ∧
    Real.sqrt (eisenNorm (twregStep α) : ℝ) ≤
      (Real.sqrt (eisenNorm α : ℝ) + Real.sqrt 19) / (3 * Real.sqrt 3) := by
  rcases eisenDReg_pairs α.1 α.2 hα with ⟨d1, d2, hd1, hd2, _, hiff, hdiff_nd⟩
  have hm1 := (hiff d1 hd1).mpr (Or.inl rfl)
  have hm2 := (hiff d2 hd2).mpr (Or.inr rfl)
  have hex : ∃ d ∈ eisenDReg,
      ((α.1 - d.1) % 9 == 0 && (α.2 - d.2) % 3 == 0 &&
        (eisenDivTau3 (α.1 - d.1, α.2 - d.2)).1 % 3 != 0) = true := by
    by_cases hq1 : (eisenDivTau3 (α.1 - d1.1, α.2 - d1.2)).1 % 3 ≠ 0
    · exact ⟨d1, hd1, by simp [hm1.1, hm1.2, hq1]⟩
    · push Not at hq1
      have hq2 : (eisenDivTau3 (α.1 - d2.1, α.2 - d2.2)).1 % 3 ≠ 0 := by
        intro h2
        have hlin := eisenDivTau3_sub_lin
          (x := (α.1 - d2.1, α.2 - d2.2)) (y := (α.1 - d1.1, α.2 - d1.2))
          (Int.dvd_of_emod_eq_zero hm2.1) (Int.dvd_of_emod_eq_zero hm2.2)
          (Int.dvd_of_emod_eq_zero hm1.1) (Int.dvd_of_emod_eq_zero hm1.2)
        have hpair : ((α.1 - d2.1) - (α.1 - d1.1), (α.2 - d2.2) - (α.2 - d1.2)) = (d1.1 - d2.1, d1.2 - d2.2) := by
          ext <;> ring
        rw [hpair] at hlin
        have hfst := congrArg Prod.fst hlin
        simp only [eisenSub] at hfst
        exact hdiff_nd (by omega)
      exact ⟨d2, hd2, by simp [hm2.1, hm2.2, hq2]⟩
  set p := fun d : ℤ × ℤ => ((α.1 - d.1) % 9 == 0 && (α.2 - d.2) % 3 == 0 &&
    (eisenDivTau3 (α.1 - d.1, α.2 - d.2)).1 % 3 != 0)
  have hsome : ∃ d, eisenDReg.find? p = some d := by
    rcases hex with ⟨d0, hd0, hp0⟩
    cases hfind : eisenDReg.find? p with
    | none => exact False.elim (List.find?_eq_none.mp hfind d0 hd0 hp0)
    | some d => exact ⟨d, rfl⟩
  rcases hsome with ⟨d, hfind⟩
  have hd_mem : d ∈ eisenDReg := List.mem_of_find?_eq_some hfind
  have hp_d : p d = true := List.find?_some hfind
  simp only [p, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp_d
  rcases hp_d with ⟨⟨hd9, hd3⟩, hq_nd⟩
  have hdig : twregDigit α = d := by simp [twregDigit, p, hfind]
  have hst : twregStep α = eisenDivTau3 (α.1 - d.1, α.2 - d.2) := by simp [twregStep, hdig]
  have hdvd1 : 9 ∣ (α.1 - d.1, α.2 - d.2).1 := Int.dvd_of_emod_eq_zero hd9
  have hdvd2 : 3 ∣ (α.1 - d.1, α.2 - d.2).2 := Int.dvd_of_emod_eq_zero hd3
  have hmul := eisenDivTau3_mul hdvd1 hdvd2
  have hre : α = eisenAdd d (eisenMul (eisenDivTau3 (α.1 - d.1, α.2 - d.2)) (-9, 6)) := by
    rw [hmul]; ext <;> simp [eisenAdd]
  have hnorm27 : 27 * eisenNorm (twregStep α) = eisenNorm (eisenSub α d) := by
    rw [hst]; exact eisenNorm_divTau3 hdvd1 hdvd2
  have hsqrt_le : Real.sqrt (eisenNorm (twregStep α) : ℝ) ≤
      (Real.sqrt (eisenNorm α : ℝ) + Real.sqrt 19) / (3 * Real.sqrt 3) := by
    have h3s3 : (3 * Real.sqrt 3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h27s : Real.sqrt (27 : ℝ) = 3 * Real.sqrt 3 := by
      rw [← h3s3, Real.sqrt_sq (by positivity)]
    have h1 : (3 * Real.sqrt 3) * Real.sqrt (eisenNorm (twregStep α) : ℝ) =
        Real.sqrt (eisenNorm (eisenSub α d) : ℝ) := by
      rw [← h27s, ← Real.sqrt_mul (by norm_num)]
      congr 1; exact_mod_cast hnorm27
    have h2 : Real.sqrt (eisenNorm (eisenSub α d) : ℝ) ≤
        Real.sqrt (eisenNorm α : ℝ) + Real.sqrt 19 := by
      have hd19 : Real.sqrt (eisenNorm d : ℝ) ≤ Real.sqrt 19 :=
        Real.sqrt_le_sqrt (by exact_mod_cast eisenDReg_basic.2.2 d hd_mem)
      linarith [eisenSqrt_sub_le α d]
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact ⟨hdig ▸ hd_mem, by rw [hst]; omega, by rw [hdig, hst]; exact hre, hsqrt_le⟩

private lemma eisenEvalBase3_append_singleton (ds : List (ℤ × ℤ)) (d : ℤ × ℤ) :
    eisenEvalBase3 (ds ++ [d]) =
      eisenAdd (eisenEvalBase3 ds) (eisenMul d (eisenPow (0, 1) (3 * ds.length))) := by
  induction ds with
  | nil => ext <;> simp [eisenEvalBase3, eisenPow, eisenMul, eisenAdd]
  | cons a t ih =>
    simp only [List.cons_append, List.length_cons, eisenEvalBase3, ih]
    rw [eisenMul_add, eisenMul_assoc]
    have hpow : eisenMul (eisenPow (0, 1) (3 * t.length)) (-9, 6) =
        eisenPow (0, 1) (3 * (t.length + 1)) := by
      rw [← eisenPow_tau3, ← eisenPow_add, show 3 * t.length + 3 = 3 * (t.length + 1) by omega]
    rw [hpow]; ext <;> simp [eisenAdd] <;> ring

private lemma twreg_unit_of_norm_lt_four {β : ℤ × ℤ} (hnd : ¬(3 ∣ β.1)) (hlt : eisenNorm β < 4) :
    eisenNorm β = 1 ∧ β ∈ eisenUnits := by
  have hnn := eisenNorm_nonneg β
  have hmod : eisenNorm β % 3 = 1 := by
    have ha : β.1 % 3 = 1 ∨ β.1 % 3 = 2 := by omega
    have hrew : eisenNorm β = β.1 * β.1 + 3 * (β.1 * β.2 + β.2 * β.2) := by simp only [eisenNorm]; ring
    rw [hrew, Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod, Int.mul_emod]
    rcases ha with h | h <;> rw [h] <;> decide
  have h1 : eisenNorm β = 1 := by omega
  refine ⟨h1, ?_⟩
  have h4 : (2 * β.1 + 3 * β.2) ^ 2 + 3 * β.2 ^ 2 = 4 := by
    have : 4 * eisenNorm β = (2 * β.1 + 3 * β.2) ^ 2 + 3 * β.2 ^ 2 := by simp only [eisenNorm]; ring
    linarith
  have hb_sq : β.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * β.1 + 3 * β.2)]
  have hb_bd : -1 ≤ β.2 ∧ β.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hb_cases : β.2 = -1 ∨ β.2 = 0 ∨ β.2 = 1 := by omega
  rcases hb_cases with hb | hb | hb
  · have ha : (2 * β.1 - 3) ^ 2 = 1 := by rw [hb] at h4; linarith
    have ha' := sq_eq_one_iff.mp ha
    have ha_cases : β.1 = 1 ∨ β.1 = 2 := by omega
    rcases ha_cases with ha' | ha'
    · rw [show β = (1, -1) from Prod.ext ha' hb]; decide
    · rw [show β = (2, -1) from Prod.ext ha' hb]; decide
  · have ha : β.1 ^ 2 = 1 := by rw [hb] at h4; linarith
    have ha_cases : β.1 = 1 ∨ β.1 = -1 := sq_eq_one_iff.mp ha
    rcases ha_cases with ha' | ha'
    · rw [show β = (1, 0) from Prod.ext ha' hb]; decide
    · rw [show β = (-1, 0) from Prod.ext ha' hb]; decide
  · have ha : (2 * β.1 + 3) ^ 2 = 1 := by rw [hb] at h4; linarith
    have ha' := sq_eq_one_iff.mp ha
    have ha_cases : β.1 = -1 ∨ β.1 = -2 := by omega
    rcases ha_cases with ha' | ha'
    · rw [show β = (-1, 1) from Prod.ext ha' hb]; decide
    · rw [show β = (-2, 1) from Prod.ext ha' hb]; decide

theorem twreg_constant_time_fixed_length_proof :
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
      ¬(3 ∣ α.1) → eisenNorm α ≤ (r : ℤ) → twregState 54 α ∈ eisenUnits) := by
  have hmain : ∀ α : ℤ × ℤ, ¬(3 ∣ α.1) → ∀ k : ℕ,
      ¬(3 ∣ (twregState k α).1) ∧ (∀ d ∈ twregDigits k α, d ∈ eisenDReg) ∧
      α = eisenAdd (eisenEvalBase3 (twregDigits k α)) (eisenMul (twregState k α) (eisenPow (0, 1) (3 * k))) ∧
      Real.sqrt (eisenNorm (twregState k α) : ℝ) ≤
        Real.sqrt (eisenNorm α : ℝ) / (3 * Real.sqrt 3) ^ k + Real.sqrt 19 / (3 * Real.sqrt 3 - 1) := by
    intro α hα k
    have hr_gt1 : (1 : ℝ) < 3 * Real.sqrt 3 := by
      have : (1 : ℝ) < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hr_pos : (0 : ℝ) < 3 * Real.sqrt 3 := by linarith
    have hr_sub : (0 : ℝ) < 3 * Real.sqrt 3 - 1 := by linarith
    induction k with
    | zero =>
      refine ⟨hα, by simp [twregDigits], by simp [twregDigits, twregState, eisenEvalBase3, eisenPow, eisenMul_one_right, eisenAdd], ?_⟩
      simp only [twregState, Function.iterate_zero, id, pow_zero, div_one]
      linarith [div_nonneg (Real.sqrt_nonneg 19) (le_of_lt hr_sub)]
    | succ j ih =>
      rcases ih with ⟨hnd_j, hdig_j, hrec_j, hbd_j⟩
      have hst := twregStep_props hnd_j
      have hstate_succ : twregState (j + 1) α = twregStep (twregState j α) := by
        simp [twregState, Function.iterate_succ_apply']
      have hdigs_succ : twregDigits (j + 1) α = twregDigits j α ++ [twregDigit (twregState j α)] := by
        simp [twregDigits, List.range_succ]
      refine ⟨hstate_succ ▸ hst.2.1, ?_, ?_, ?_⟩
      · intro d hd; rw [hdigs_succ, List.mem_append] at hd
        rcases hd with hd' | hd'
        · exact hdig_j d hd'
        · rw [List.mem_singleton.mp hd']; exact hst.1
      · rw [hdigs_succ, eisenEvalBase3_append_singleton, hstate_succ]
        have hlen_j : (twregDigits j α).length = j := by simp [twregDigits]
        rw [hlen_j]
        conv_lhs => rw [hrec_j]
        conv_lhs => rw [hst.2.2.1]
        rw [eisenMul_add, eisenMul_assoc]
        have hpow : eisenMul (-9, 6) (eisenPow (0, 1) (3 * j)) = eisenPow (0, 1) (3 * (j + 1)) := by
          rw [eisenMul_comm, ← eisenPow_tau3, ← eisenPow_add, show 3 * j + 3 = 3 * (j + 1) by omega]
        rw [hpow]; ext <;> simp [eisenAdd] <;> ring
      · rw [hstate_succ]
        have hstep_le : Real.sqrt (eisenNorm (twregStep (twregState j α)) : ℝ) ≤
            (Real.sqrt (eisenNorm (twregState j α) : ℝ) + Real.sqrt 19) / (3 * Real.sqrt 3) := hst.2.2.2
        have hcomb : (Real.sqrt (eisenNorm (twregState j α) : ℝ) + Real.sqrt 19) / (3 * Real.sqrt 3) ≤
            (Real.sqrt (eisenNorm α : ℝ) / (3 * Real.sqrt 3) ^ j + Real.sqrt 19 / (3 * Real.sqrt 3 - 1) +
              Real.sqrt 19) / (3 * Real.sqrt 3) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hr_pos)
        have hgeom : (Real.sqrt (eisenNorm α : ℝ) / (3 * Real.sqrt 3) ^ j +
            Real.sqrt 19 / (3 * Real.sqrt 3 - 1) + Real.sqrt 19) / (3 * Real.sqrt 3) =
            Real.sqrt (eisenNorm α : ℝ) / (3 * Real.sqrt 3) ^ (j + 1) +
            Real.sqrt 19 / (3 * Real.sqrt 3 - 1) := by
          rw [pow_succ]; field_simp [ne_of_gt hr_pos, ne_of_gt hr_sub]; ring
        linarith
  refine ⟨eisenDReg_basic.1, eisenDReg_basic.2.1, eisenDReg_basic.2.2, eisenDReg_pairs,
    fun α hα k => hmain α hα k, fun β hnd hlt => twreg_unit_of_norm_lt_four hnd hlt, ?_⟩
  intro r hr α hα hnorm
  have hr_le : (r : ℤ) ≤ 2 ^ 256 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      norm_num [secp256k1_r, bls12_381_r, pallas_r, vesta_r, pallas_p]
  have ⟨hnd54, _, _, hbd54⟩ := hmain α hα 54
  have hpow54 : (3 * Real.sqrt 3) ^ 54 = (3 : ℝ) ^ 81 := by
    have h2 : (3 * Real.sqrt 3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc (3 * Real.sqrt 3) ^ 54 = ((3 * Real.sqrt 3) ^ 2) ^ 27 := by rw [← pow_mul]
      _ = (27 : ℝ) ^ 27 := by rw [h2]
      _ = ((3 : ℝ) ^ 3) ^ 27 := by norm_num
      _ = (3 : ℝ) ^ 81 := by rw [← pow_mul]
  have h1 : Real.sqrt (eisenNorm α : ℝ) / (3 * Real.sqrt 3) ^ 54 ≤ (77 : ℝ) / 100 := by
    rw [hpow54, div_le_iff₀ (by positivity)]
    have hsq : Real.sqrt (eisenNorm α : ℝ) ≤ (2 : ℝ) ^ 128 := by
      have : (eisenNorm α : ℝ) ≤ ((2 : ℝ) ^ 128) ^ 2 := by
        have hle : eisenNorm α ≤ 2 ^ 256 := le_trans hnorm hr_le
        have : ((2 : ℝ) ^ 128) ^ 2 = (2 : ℝ) ^ 256 := by rw [← pow_mul]
        rw [this]; exact_mod_cast hle
      calc Real.sqrt (eisenNorm α : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ 128) ^ 2) := Real.sqrt_le_sqrt this
        _ = (2 : ℝ) ^ 128 := Real.sqrt_sq (by positivity)
    have hnum : (2 : ℝ) ^ 128 ≤ (77 : ℝ) / 100 * (3 : ℝ) ^ 81 := by norm_num
    linarith
  have h2 : Real.sqrt 19 / (3 * Real.sqrt 3 - 1) < (44 : ℝ) / 41 := by
    have h19 : Real.sqrt 19 < (44 : ℝ) / 10 := by
      have : (Real.sqrt 19) ^ 2 < ((44 : ℝ) / 10) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 19]
    have h3 : (51 : ℝ) / 10 < 3 * Real.sqrt 3 := by
      have : ((51 : ℝ) / 10) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hlt2 : Real.sqrt (eisenNorm (twregState 54 α) : ℝ) < 2 := by linarith
  have hlt4 : eisenNorm (twregState 54 α) < 4 := by
    have hsq : (Real.sqrt (eisenNorm (twregState 54 α) : ℝ)) ^ 2 < (2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt2 (Real.sqrt_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (by exact_mod_cast eisenNorm_nonneg _)] at hsq
    have : (eisenNorm (twregState 54 α) : ℝ) < 4 := by linarith
    exact_mod_cast this
  exact (twreg_unit_of_norm_lt_four hnd54 hlt4).2

end J0CompleteGLV
