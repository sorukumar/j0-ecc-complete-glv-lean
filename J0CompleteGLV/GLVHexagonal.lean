/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import J0CompleteGLV.Defs

/-!
# Sharp GLV Hexagonal `ℓ_∞` Geometry and Certified `libsecp256k1` / 4-Curve Bounds (Theorems 4–5)

Proves:
- Theorem 4 (`glv_hexagonal_linf_covering_radius_proof`): universal hexagonal identity
  `4r - 3(x + y)² = (x - y)²`, constructive hexagonal `ℓ_∞` GLV splitting with bound
  `max |k₁| |k₂| ≤ ⌊(x + y)/2⌋`, and unconditional exact tightness for all `x, y > 0`.
- Theorem 5 (`libsecp256k1_split_lambda_certified_proof`): zero-overflow certification of
  `libsecp256k1`'s 384-bit fixed-point Babai split for all `0 ≤ k < r`, contrast with hexagonal
  `ℓ_∞` splitting on `secp256k1`, and certified hexagonal bounds on `BLS12-381`, `Pallas`, and
  `Vesta` (including saturation within `10⁻²⁵` of `√(r/3)` on `Pallas`/`Vesta`).
-/

@[expose] public section

namespace J0CompleteGLV

/-! ## Theorem 4: Universal Hexagonal `ℓ_∞` GLV Covering Radius & Tightness -/

private lemma lattice_vec_mod {x y lam : ℤ}
    (hxy : x - y * lam ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2])
    (hlam : lam ^ 2 + lam + 1 ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2]) :
    let r := x ^ 2 + x * y + y ^ 2
    (x + (-y) * lam ≡ 0 [ZMOD r]) ∧ (y + (x + y) * lam ≡ 0 [ZMOD r]) := by
  set r := x ^ 2 + x * y + y ^ 2
  have h1 : x + (-y) * lam ≡ 0 [ZMOD r] := by
    simpa [sub_eq_add_neg, neg_mul] using hxy
  have h2 : y + (x + y) * lam ≡ 0 [ZMOD r] := by
    have ha : (x - y * lam) * lam ≡ 0 [ZMOD r] := by simpa using hxy.mul_right lam
    have hb : y * (lam ^ 2 + lam + 1) ≡ 0 [ZMOD r] := by simpa using hlam.mul_left y
    have hsum : (x - y * lam) * lam + y * (lam ^ 2 + lam + 1) ≡ 0 [ZMOD r] := by
      simpa using ha.add hb
    simpa only [show (x - y * lam) * lam + y * (lam ^ 2 + lam + 1) = y + (x + y) * lam by ring] using hsum
  exact ⟨h1, h2⟩

private lemma abs_le_half_iff {z s : ℤ} :
    |z| ≤ s / 2 ↔ -s ≤ 2 * z ∧ 2 * z ≤ s := by
  rw [abs_le]
  omega

private lemma hex_four_corner {x y r rem1 rem3 : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hr : r = x ^ 2 + x * y + y ^ 2)
    (h1a : 0 ≤ rem1) (h1b : rem1 ≤ r) (h3a : 0 ≤ rem3) (h3b : rem3 ≤ r)
    (u v : ℤ) (hu : r * u = rem1 * x + rem3 * y)
    (hv : r * v = -rem1 * y + rem3 * (x + y))
    (hu_le : 2 * u ≤ x + y) :
    (max |u| |v| ≤ (x + y) / 2) ∨
    (max |u - x| |v + y| ≤ (x + y) / 2) ∨
    (max |u - y| |v - (x + y)| ≤ (x + y) / 2) := by
  have hr_pos : 0 < r := by rw [hr]; nlinarith
  have hu_ge : 0 ≤ u := by nlinarith
  by_cases hv_ok : -(x + y) ≤ 2 * v ∧ 2 * v ≤ x + y
  · left
    rw [max_le_iff, abs_le_half_iff, abs_le_half_iff]
    exact ⟨⟨by omega, hu_le⟩, hv_ok⟩
  · by_cases hv_hi : x + y < 2 * v
    · right; right
      rw [max_le_iff, abs_le_half_iff, abs_le_half_iff]
      have hrem3 : r < 2 * rem3 := by
        have h1 : r * (x + y) < 2 * (r * v) := by
          calc r * (x + y) < r * (2 * v) := mul_lt_mul_of_pos_left hv_hi hr_pos
            _ = 2 * (r * v) := by ring
        have h2 : 2 * (r * v) ≤ 2 * rem3 * (x + y) := by
          rw [hv]; nlinarith
        have h3 : r * (x + y) < (2 * rem3) * (x + y) := lt_of_lt_of_le h1 h2
        exact lt_of_mul_lt_mul_right h3 (by omega)
      have hru1 : -r * (x + y) ≤ 2 * r * (u - y) := by
        have h1 : 2 * r * (u - y) = 2 * rem1 * x + (2 * rem3 - 2 * r) * y := by linear_combination 2 * hu
        have h2 : 0 ≤ 2 * rem1 * x := by nlinarith
        have h3 : -r * y ≤ (2 * rem3 - 2 * r) * y := by nlinarith
        have h4 : -r * (x + y) ≤ -r * y := by nlinarith
        linarith
      have hru2 : 2 * r * (u - y) ≤ r * (x + y) := by
        have h1 : r * (2 * u) ≤ r * (x + y) := mul_le_mul_of_nonneg_left hu_le (le_of_lt hr_pos)
        have h2 : 0 ≤ 2 * r * y := by nlinarith
        linarith
      have hrv1 : -r * (x + y) ≤ 2 * r * (v - (x + y)) := by
        have h1 : r * (x + y) < r * (2 * v) := mul_lt_mul_of_pos_left hv_hi hr_pos
        linarith
      have hrv2 : 2 * r * (v - (x + y)) ≤ r * (x + y) := by
        have h1 : r * v ≤ r * (x + y) := by rw [hv]; nlinarith
        have h2 : 0 ≤ r * (x + y) := by nlinarith
        linarith
      exact ⟨⟨le_of_mul_le_mul_left (by linarith) hr_pos, le_of_mul_le_mul_left (by linarith) hr_pos⟩,
        ⟨le_of_mul_le_mul_left (by linarith) hr_pos, le_of_mul_le_mul_left (by linarith) hr_pos⟩⟩
    · right; left
      have hv_lo : 2 * v < -(x + y) := by omega
      rw [max_le_iff, abs_le_half_iff, abs_le_half_iff]
      have hrem1 : r < 2 * rem1 := by
        have h1 : 2 * (r * v) < -(r * (x + y)) := by
          calc 2 * (r * v) = r * (2 * v) := by ring
            _ < r * -(x + y) := mul_lt_mul_of_pos_left hv_lo hr_pos
            _ = -(r * (x + y)) := by ring
        have h2 : -(2 * rem1 * y) ≤ 2 * (r * v) := by rw [hv]; nlinarith
        have h3 : r * y < r * (x + y) := by nlinarith
        have h4 : r * y < (2 * rem1) * y := by linarith
        exact lt_of_mul_lt_mul_right h4 (by omega)
      have hru1 : -r * (x + y) ≤ 2 * r * (u - x) := by
        have h1 : 2 * r * (u - x) = (2 * rem1 - 2 * r) * x + 2 * rem3 * y := by linear_combination 2 * hu
        have h2 : 0 ≤ 2 * rem3 * y := by nlinarith
        have h3 : -r * x ≤ (2 * rem1 - 2 * r) * x := by nlinarith
        have h4 : -r * (x + y) ≤ -r * x := by nlinarith
        linarith
      have hru2 : 2 * r * (u - x) ≤ r * (x + y) := by
        have h1 : r * (2 * u) ≤ r * (x + y) := mul_le_mul_of_nonneg_left hu_le (le_of_lt hr_pos)
        have h2 : 0 ≤ 2 * r * x := by nlinarith
        linarith
      have hrv1 : -r * (x + y) ≤ 2 * r * (v + y) := by
        have h1 : 2 * r * (v + y) = 2 * (r - rem1) * y + 2 * rem3 * (x + y) := by linear_combination 2 * hv
        have h2 : 0 ≤ 2 * (r - rem1) * y := by nlinarith
        have h3 : 0 ≤ 2 * rem3 * (x + y) := by nlinarith
        have h4 : 0 ≤ r * (x + y) := by nlinarith
        linarith
      have hrv2 : 2 * r * (v + y) ≤ r * (x + y) := by
        have h1 : r * (2 * v) < r * -(x + y) := mul_lt_mul_of_pos_left hv_lo hr_pos
        have h2 : 2 * r * y ≤ 2 * r * (x + y) := by nlinarith
        linarith
      exact ⟨⟨le_of_mul_le_mul_left (by linarith) hr_pos, le_of_mul_le_mul_left (by linarith) hr_pos⟩,
        ⟨le_of_mul_le_mul_left (by linarith) hr_pos, le_of_mul_le_mul_left (by linarith) hr_pos⟩⟩

theorem glv_hexagonal_linf_covering_radius_proof {x y lam : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x - y * lam ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2])
    (hlam : lam ^ 2 + lam + 1 ≡ 0 [ZMOD x ^ 2 + x * y + y ^ 2]) :
    let r : ℤ := x ^ 2 + x * y + y ^ 2
    (4 * r - 3 * (x + y) ^ 2 = (x - y) ^ 2 ∧ ((x + y : ℝ) / 2) ^ 2 ≤ (r : ℝ) / 3) ∧
    (∀ k : ℤ, ∃ k1 k2 : ℤ, k ≡ k1 + k2 * lam [ZMOD r] ∧ max |k1| |k2| ≤ (x + y) / 2) ∧
    (∃ k : ℤ, ∀ k1 k2 : ℤ, k ≡ k1 + k2 * lam [ZMOD r] → (x + y) / 2 ≤ max |k1| |k2|) := by
  set r : ℤ := x ^ 2 + x * y + y ^ 2
  have hr_pos : 0 < r := by simp only [r]; nlinarith
  have ⟨hv1, hv3⟩ := lattice_vec_mod hxy hlam
  have hshift : ∀ (k c1 c3 : ℤ),
      k ≡ (k - c1 * x - c3 * y) + (c1 * y - c3 * (x + y)) * lam [ZMOD r] := by
    intro k c1 c3
    have h1 : c1 * (x + (-y) * lam) ≡ 0 [ZMOD r] := by simpa using hv1.mul_left c1
    have h3 : c3 * (y + (x + y) * lam) ≡ 0 [ZMOD r] := by simpa using hv3.mul_left c3
    have h0 : c1 * (x + (-y) * lam) + c3 * (y + (x + y) * lam) ≡ 0 [ZMOD r] := by
      simpa using h1.add h3
    have hsub : k - (c1 * (x + (-y) * lam) + c3 * (y + (x + y) * lam)) ≡ k [ZMOD r] := by
      simpa using h0.sub_left k
    simpa only [show k - (c1 * (x + (-y) * lam) + c3 * (y + (x + y) * lam)) =
      (k - c1 * x - c3 * y) + (c1 * y - c3 * (x + y)) * lam by ring] using hsub.symm
  refine ⟨⟨by ring, ?_⟩, ?_, ?_⟩
  · -- Part (i): ((x + y : ℝ) / 2)^2 ≤ (r : ℝ) / 3
    have hreal : (r : ℝ) = (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 := by
      simp only [r]; push_cast; ring
    rw [hreal]
    nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ))]
  · -- Part (ii): Constructive Hexagonal ℓ_∞ GLV Splitting
    intro k
    set c1 := (k * (x + y)) / r
    set c3 := (k * y) / r
    set rem1 := (k * (x + y)) % r
    set rem3 := (k * y) % r
    have hdiv1 : r * c1 + rem1 = k * (x + y) := Int.mul_ediv_add_emod (k * (x + y)) r
    have hdiv3 : r * c3 + rem3 = k * y := Int.mul_ediv_add_emod (k * y) r
    have hrem1_lo : 0 ≤ rem1 := Int.emod_nonneg _ (ne_of_gt hr_pos)
    have hrem1_hi : rem1 < r := Int.emod_lt_of_pos _ hr_pos
    have hrem3_lo : 0 ≤ rem3 := Int.emod_nonneg _ (ne_of_gt hr_pos)
    have hrem3_hi : rem3 < r := Int.emod_lt_of_pos _ hr_pos
    set u := k - c1 * x - c3 * y
    set v := c1 * y - c3 * (x + y)
    have hru : r * u = rem1 * x + rem3 * y := by
      have hrdef : r = x ^ 2 + x * y + y ^ 2 := rfl
      have hudef : u = k - c1 * x - c3 * y := rfl
      linear_combination r * hudef - x * hdiv1 - y * hdiv3 + k * hrdef
    have hrv : r * v = -rem1 * y + rem3 * (x + y) := by
      have hvdef : v = c1 * y - c3 * (x + y) := rfl
      linear_combination r * hvdef + y * hdiv1 - (x + y) * hdiv3
    by_cases hule : 2 * u ≤ x + y
    · rcases hex_four_corner hx hy rfl hrem1_lo (le_of_lt hrem1_hi) hrem3_lo (le_of_lt hrem3_hi)
          u v hru hrv hule with h | h | h
      · exact ⟨u, v, hshift k c1 c3, h⟩
      · refine ⟨u - x, v + y, ?_, h⟩
        have := hshift k (c1 + 1) c3
        simpa [u, v, show k - (c1 + 1) * x - c3 * y = k - c1 * x - c3 * y - x by ring,
          show (c1 + 1) * y - c3 * (x + y) = c1 * y - c3 * (x + y) + y by ring] using this
      · refine ⟨u - y, v - (x + y), ?_, h⟩
        have := hshift k c1 (c3 + 1)
        simpa [u, v, show k - c1 * x - (c3 + 1) * y = k - c1 * x - c3 * y - y by ring,
          show c1 * y - (c3 + 1) * (x + y) = c1 * y - c3 * (x + y) - (x + y) by ring] using this
    · -- Reflect across v2 = (x + y, x)
      set u' := x + y - u
      set v' := x - v
      have hru' : r * u' = (r - rem1) * x + (r - rem3) * y := by
        have : u' = x + y - u := rfl
        linear_combination r * this - hru
      have hrv' : r * v' = -(r - rem1) * y + (r - rem3) * (x + y) := by
        have : v' = x - v := rfl
        linear_combination r * this - hrv
      have hu'le : 2 * u' ≤ x + y := by omega
      rcases hex_four_corner hx hy rfl (by omega) (by omega) (by omega) (by omega)
          u' v' hru' hrv' hu'le with h | h | h
      · refine ⟨u - (x + y), v - x, ?_, ?_⟩
        · have := hshift k (c1 + 1) (c3 + 1)
          simpa [u, v, show k - (c1 + 1) * x - (c3 + 1) * y = k - c1 * x - c3 * y - (x + y) by ring,
            show (c1 + 1) * y - (c3 + 1) * (x + y) = c1 * y - c3 * (x + y) - x by ring] using this
        · have e1 : |u - (x + y)| = |u'| := by rw [show u - (x + y) = -u' by simp only [u']; ring, abs_neg]
          have e2 : |v - x| = |v'| := by rw [show v - x = -v' by simp only [v']; ring, abs_neg]
          rwa [e1, e2]
      · refine ⟨u - y, v - (x + y), ?_, ?_⟩
        · have := hshift k c1 (c3 + 1)
          simpa [u, v, show k - c1 * x - (c3 + 1) * y = k - c1 * x - c3 * y - y by ring,
            show c1 * y - (c3 + 1) * (x + y) = c1 * y - c3 * (x + y) - (x + y) by ring] using this
        · have e1 : |u - y| = |u' - x| := by rw [show u - y = -(u' - x) by simp only [u']; ring, abs_neg]
          have e2 : |v - (x + y)| = |v' + y| := by rw [show v - (x + y) = -(v' + y) by simp only [v']; ring, abs_neg]
          rwa [e1, e2]
      · refine ⟨u - x, v + y, ?_, ?_⟩
        · have := hshift k (c1 + 1) c3
          simpa [u, v, show k - (c1 + 1) * x - c3 * y = k - c1 * x - c3 * y - x by ring,
            show (c1 + 1) * y - c3 * (x + y) = c1 * y - c3 * (x + y) + y by ring] using this
        · have e1 : |u - x| = |u' - y| := by rw [show u - x = -(u' - y) by simp only [u']; ring, abs_neg]
          have e2 : |v + y| = |v' - (x + y)| := by rw [show v + y = -(v' - (x + y)) by simp only [v']; ring, abs_neg]
          rwa [e1, e2]
  · -- Part (iii): Exact Tightness at k = m + h * lam, m = (x + y) / 2, h = x / 2
    set m := (x + y) / 2
    set h := x / 2
    refine ⟨m + h * lam, ?_⟩
    intro k1 k2 hmod
    by_contra hlt
    push Not at hlt
    have hk1 : |k1| ≤ m - 1 := by omega
    have hk2 : |k2| ≤ m - 1 := by omega
    set du := m - k1
    set dv := h - k2
    have hduv : du + dv * lam ≡ 0 [ZMOD r] := by
      have hsub : (m + h * lam) - (k1 + k2 * lam) ≡ 0 [ZMOD r] := by
        simpa using hmod.sub_right (k1 + k2 * lam)
      simpa only [show (m + h * lam) - (k1 + k2 * lam) = du + dv * lam by simp only [du, dv]; ring] using hsub
    have hd1 : r ∣ (x + y) * du - y * dv := by
      rw [← Int.modEq_zero_iff_dvd]
      have hA : (x + y) * (du + dv * lam) ≡ 0 [ZMOD r] := by simpa using hduv.mul_left (x + y)
      have hB : dv * (y + (x + y) * lam) ≡ 0 [ZMOD r] := by simpa using hv3.mul_left dv
      have hD := hA.sub hB
      simp only [sub_zero] at hD
      simpa only [show (x + y) * (du + dv * lam) - dv * (y + (x + y) * lam) =
        (x + y) * du - y * dv by ring] using hD
    have hd3 : r ∣ y * du + x * dv := by
      rw [← Int.modEq_zero_iff_dvd]
      have hA : y * (du + dv * lam) ≡ 0 [ZMOD r] := by simpa using hduv.mul_left y
      have hB : dv * (x - y * lam) ≡ 0 [ZMOD r] := by simpa using hxy.mul_left dv
      have hS := hA.add hB
      simp only [add_zero] at hS
      simpa only [show y * (du + dv * lam) + dv * (x - y * lam) = y * du + x * dv by ring] using hS
    rcases hd1 with ⟨c1, hc1⟩
    rcases hd3 with ⟨c3, hc3⟩
    have hdu_eq : du = c1 * x + c3 * y := by
      have : r * du = r * (c1 * x + c3 * y) := by
        calc r * du = (x ^ 2 + x * y + y ^ 2) * du := rfl
          _ = x * ((x + y) * du - y * dv) + y * (y * du + x * dv) := by ring
          _ = x * (r * c1) + y * (r * c3) := by rw [hc1, hc3]
          _ = r * (c1 * x + c3 * y) := by ring
      exact mul_left_cancel₀ (ne_of_gt hr_pos) this
    have hdv_eq : dv = -c1 * y + c3 * (x + y) := by
      have : r * dv = r * (-c1 * y + c3 * (x + y)) := by
        calc r * dv = (x ^ 2 + x * y + y ^ 2) * dv := rfl
          _ = -y * ((x + y) * du - y * dv) + (x + y) * (y * du + x * dv) := by ring
          _ = -y * (r * c1) + (x + y) * (r * c3) := by rw [hc1, hc3]
          _ = r * (-c1 * y + c3 * (x + y)) := by ring
      exact mul_left_cancel₀ (ne_of_gt hr_pos) this
    have hdu_lo : 1 ≤ c1 * x + c3 * y := by
      rw [← hdu_eq]; have := (abs_le.mp hk1).2; omega
    have hdu_hi : c1 * x + c3 * y ≤ 2 * m - 1 := by
      rw [← hdu_eq]; have := (abs_le.mp hk1).1; omega
    have hdv_lo : h - m + 1 ≤ -c1 * y + c3 * (x + y) := by
      rw [← hdv_eq]; have := (abs_le.mp hk2).2; omega
    have hdv_hi : -c1 * y + c3 * (x + y) ≤ h + m - 1 := by
      rw [← hdv_eq]; have := (abs_le.mp hk2).1; omega
    have h2m : 2 * m ≤ x + y := by omega
    have hhm : h ≤ m := by omega
    have h2h : x - 1 ≤ 2 * h := by omega
    by_cases hc3_pos : 1 ≤ c3
    · have hc1_le : c1 ≤ 0 := by
        by_contra hc1_pos
        have : 1 ≤ c1 := by omega
        have : x + y ≤ c1 * x + c3 * y := by nlinarith
        omega
      have : x + y ≤ -c1 * y + c3 * (x + y) := by nlinarith
      omega
    · have hc3_le : c3 ≤ 0 := by omega
      have hc1_pos : 1 ≤ c1 := by
        by_contra hc1_le
        have : c1 * x + c3 * y ≤ 0 := by nlinarith
        omega
      have : -c1 * y + c3 * (x + y) ≤ -y := by nlinarith
      omega

/-! ## Theorem 5: Certified `libsecp256k1` Split and 4-Curve Hexagonal Bounds -/

private lemma int_abs_le_of_mul_lt {M z B : ℤ} (hM : 0 < M)
    (hhi : M * z < M * (B + 1)) (hlo : -(M * (B + 1)) < M * z) : |z| ≤ B := by
  have hz1 : z < B + 1 := lt_of_mul_lt_mul_left hhi (le_of_lt hM)
  have hz2 : -(B + 1) < z := lt_of_mul_lt_mul_left (by rw [mul_neg]; exact hlo) (le_of_lt hM)
  rw [abs_le]; omega

set_option exponentiation.threshold 512 in
theorem libsecp256k1_split_lambda_certified_proof :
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
        max |k1| |k2| ≤ (vesta_x + vesta_y) / 2) := by
  have hsecp_r : secp256k1_a1 ^ 2 + secp256k1_a1 * secp256k1_mb1 + secp256k1_mb1 ^ 2 = (secp256k1_r : ℤ) := by
    norm_num [secp256k1_a1, secp256k1_mb1, secp256k1_r]
  have hsecp_a2 : secp256k1_a1 + secp256k1_mb1 = secp256k1_a2 := by
    norm_num [secp256k1_a1, secp256k1_mb1, secp256k1_a2]
  have hsecp_xy : secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨-98834128363575826231712400374302886273, ?_⟩
    norm_num [secp256k1_a1, secp256k1_mb1, secp256k1_lam, secp256k1_r]
  have hsecp_lam : (secp256k1_lam : ℤ) ^ 2 + (secp256k1_lam : ℤ) + 1 ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨12286276166636580012140862095472453253950970278553425451194017527274075467639, ?_⟩
    norm_num [secp256k1_lam, secp256k1_r]
  have hsecp_v2 : secp256k1_a2 + secp256k1_a1 * (secp256k1_lam : ℤ) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
    have hA : (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) * (secp256k1_lam : ℤ) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
      simpa using hsecp_xy.mul_right (secp256k1_lam : ℤ)
    have hB : secp256k1_mb1 * ((secp256k1_lam : ℤ) ^ 2 + (secp256k1_lam : ℤ) + 1) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
      simpa using hsecp_lam.mul_left secp256k1_mb1
    have hS : (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) * (secp256k1_lam : ℤ) +
        secp256k1_mb1 * ((secp256k1_lam : ℤ) ^ 2 + (secp256k1_lam : ℤ) + 1) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
      simpa using hA.add hB
    have hC : ((secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) * (secp256k1_lam : ℤ) +
        secp256k1_mb1 * ((secp256k1_lam : ℤ) ^ 2 + (secp256k1_lam : ℤ) + 1)) +
        (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
      simpa using hS.add hsecp_xy
    have heq : ((secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) * (secp256k1_lam : ℤ) +
        secp256k1_mb1 * ((secp256k1_lam : ℤ) ^ 2 + (secp256k1_lam : ℤ) + 1)) +
        (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) =
        secp256k1_a2 + secp256k1_a1 * (secp256k1_lam : ℤ) := by
      rw [← hsecp_a2]; ring
    rwa [heq] at hC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: libsecp256k1 384-bit Babai split bounds
    intro k hk0 hkr
    set c1 : ℤ := (k * secp256k1_g1 + 2 ^ 383) / 2 ^ 384
    set c2 : ℤ := (k * secp256k1_g2 + 2 ^ 383) / 2 ^ 384
    set k1 : ℤ := k - c1 * secp256k1_a1 - c2 * secp256k1_a2
    set k2 : ℤ := c1 * secp256k1_mb1 - c2 * secp256k1_a1
    change k ≡ k1 + k2 * (secp256k1_lam : ℤ) [ZMOD (secp256k1_r : ℤ)] ∧
      |k1| ≤ (secp256k1_a1 + secp256k1_a2) / 2 ∧ 10 ^ 6 * |k1| < 635386 * 2 ^ 128 ∧ |k1| < 2 ^ 128 ∧
      |k2| ≤ secp256k1_a2 / 2 ∧ 10 ^ 6 * |k2| < 540607 * 2 ^ 128 ∧ |k2| < 2 ^ 128
    have hmod : k ≡ k1 + k2 * (secp256k1_lam : ℤ) [ZMOD (secp256k1_r : ℤ)] := by
      have hc1 : c1 * (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
        simpa using hsecp_xy.mul_left c1
      have hc2 : c2 * (secp256k1_a2 + secp256k1_a1 * (secp256k1_lam : ℤ)) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
        simpa using hsecp_v2.mul_left c2
      have h0 : c1 * (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) +
          c2 * (secp256k1_a2 + secp256k1_a1 * (secp256k1_lam : ℤ)) ≡ 0 [ZMOD (secp256k1_r : ℤ)] := by
        simpa using hc1.add hc2
      have hs : k - (c1 * (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) +
          c2 * (secp256k1_a2 + secp256k1_a1 * (secp256k1_lam : ℤ))) ≡ k [ZMOD (secp256k1_r : ℤ)] := by
        simpa using h0.sub_left k
      simpa only [show k - (c1 * (secp256k1_a1 - secp256k1_mb1 * (secp256k1_lam : ℤ)) +
        c2 * (secp256k1_a2 + secp256k1_a1 * (secp256k1_lam : ℤ))) =
        k1 + k2 * (secp256k1_lam : ℤ) by simp only [k1, k2]; ring] using hs.symm
    set e1 : ℤ := 2 ^ 384 * c1 - k * secp256k1_g1
    set e2 : ℤ := 2 ^ 384 * c2 - k * secp256k1_g2
    have hdiv1 : 2 ^ 384 * c1 + (k * secp256k1_g1 + 2 ^ 383) % 2 ^ 384 = k * secp256k1_g1 + 2 ^ 383 :=
      Int.mul_ediv_add_emod (k * secp256k1_g1 + 2 ^ 383) (2 ^ 384)
    have hdiv2 : 2 ^ 384 * c2 + (k * secp256k1_g2 + 2 ^ 383) % 2 ^ 384 = k * secp256k1_g2 + 2 ^ 383 :=
      Int.mul_ediv_add_emod (k * secp256k1_g2 + 2 ^ 383) (2 ^ 384)
    have he1_lo : -(2 ^ 383 : ℤ) ≤ e1 := by
      have := Int.emod_lt_of_pos (k * secp256k1_g1 + 2 ^ 383) (by positivity : (0 : ℤ) < 2 ^ 384)
      have he1d : e1 = 2 ^ 384 * c1 - k * secp256k1_g1 := rfl
      omega
    have he1_hi : e1 ≤ 2 ^ 383 := by
      have := Int.emod_nonneg (k * secp256k1_g1 + 2 ^ 383) (by positivity : (2 ^ 384 : ℤ) ≠ 0)
      have he1d : e1 = 2 ^ 384 * c1 - k * secp256k1_g1 := rfl
      omega
    have he2_lo : -(2 ^ 383 : ℤ) ≤ e2 := by
      have := Int.emod_lt_of_pos (k * secp256k1_g2 + 2 ^ 383) (by positivity : (0 : ℤ) < 2 ^ 384)
      have he2d : e2 = 2 ^ 384 * c2 - k * secp256k1_g2 := rfl
      omega
    have he2_hi : e2 ≤ 2 ^ 383 := by
      have := Int.emod_nonneg (k * secp256k1_g2 + 2 ^ 383) (by positivity : (2 ^ 384 : ℤ) ≠ 0)
      have he2d : e2 = 2 ^ 384 * c2 - k * secp256k1_g2 := rfl
      omega
    set d1 : ℤ := secp256k1_g1 * (secp256k1_r : ℤ) - 2 ^ 384 * secp256k1_a1
    set d2 : ℤ := secp256k1_g2 * (secp256k1_r : ℤ) - 2 ^ 384 * secp256k1_mb1
    have hd1_pos : 0 ≤ d1 := by norm_num [d1, secp256k1_g1, secp256k1_r, secp256k1_a1]
    have hd2_neg : d2 ≤ 0 := by norm_num [d2, secp256k1_g2, secp256k1_r, secp256k1_mb1]
    have ha1_pos : 0 ≤ secp256k1_a1 := by norm_num [secp256k1_a1]
    have hmb1_pos : 0 ≤ secp256k1_mb1 := by norm_num [secp256k1_mb1]
    have ha2_pos : 0 ≤ secp256k1_a2 := by norm_num [secp256k1_a2]
    have hr_pos : (0 : ℤ) < (secp256k1_r : ℤ) := by norm_num [secp256k1_r]
    have hM_pos : (0 : ℤ) < (secp256k1_r : ℤ) * 2 ^ 384 := mul_pos hr_pos (by positivity)
    have hdet : secp256k1_a1 ^ 2 + secp256k1_mb1 * secp256k1_a2 = (secp256k1_r : ℤ) := by
      rw [← hsecp_a2]; linear_combination hsecp_r
    set f1 : ℤ := k * d1 + (secp256k1_r : ℤ) * e1
    set f2 : ℤ := k * d2 + (secp256k1_r : ℤ) * e2
    have hk1_id : (secp256k1_r : ℤ) * 2 ^ 384 * k1 = -(secp256k1_a1 * f1 + secp256k1_a2 * f2) := by
      have hc1_eq : 2 ^ 384 * c1 = k * secp256k1_g1 + e1 := by simp only [e1]; ring
      have hc2_eq : 2 ^ 384 * c2 = k * secp256k1_g2 + e2 := by simp only [e2]; ring
      have : (secp256k1_r : ℤ) * 2 ^ 384 * k1 =
          (secp256k1_r : ℤ) * 2 ^ 384 * k - (secp256k1_r : ℤ) * secp256k1_a1 * (2 ^ 384 * c1) -
          (secp256k1_r : ℤ) * secp256k1_a2 * (2 ^ 384 * c2) := by simp only [k1]; ring
      rw [this, hc1_eq, hc2_eq]
      have hf1 : f1 = k * (secp256k1_g1 * (secp256k1_r : ℤ) - 2 ^ 384 * secp256k1_a1) + (secp256k1_r : ℤ) * e1 := rfl
      have hf2 : f2 = k * (secp256k1_g2 * (secp256k1_r : ℤ) - 2 ^ 384 * secp256k1_mb1) + (secp256k1_r : ℤ) * e2 := rfl
      rw [hf1, hf2]; linear_combination -(2 ^ 384 * k) * hdet
    have hk2_id : (secp256k1_r : ℤ) * 2 ^ 384 * k2 = secp256k1_mb1 * f1 - secp256k1_a1 * f2 := by
      have hc1_eq : 2 ^ 384 * c1 = k * secp256k1_g1 + e1 := by simp only [e1]; ring
      have hc2_eq : 2 ^ 384 * c2 = k * secp256k1_g2 + e2 := by simp only [e2]; ring
      have : (secp256k1_r : ℤ) * 2 ^ 384 * k2 =
          (secp256k1_r : ℤ) * secp256k1_mb1 * (2 ^ 384 * c1) -
          (secp256k1_r : ℤ) * secp256k1_a1 * (2 ^ 384 * c2) := by simp only [k2]; ring
      rw [this, hc1_eq, hc2_eq]
      have hf1 : f1 = k * (secp256k1_g1 * (secp256k1_r : ℤ) - 2 ^ 384 * secp256k1_a1) + (secp256k1_r : ℤ) * e1 := rfl
      have hf2 : f2 = k * (secp256k1_g2 * (secp256k1_r : ℤ) - 2 ^ 384 * secp256k1_mb1) + (secp256k1_r : ℤ) * e2 := rfl
      rw [hf1, hf2]; ring
    set B1 : ℤ := (secp256k1_r : ℤ) * (2 ^ 383 + d1)
    set B2 : ℤ := (secp256k1_r : ℤ) * (2 ^ 383 - d2)
    have hf1_hi : f1 ≤ B1 := by
      have hkd1 : k * d1 ≤ (secp256k1_r : ℤ) * d1 := mul_le_mul_of_nonneg_right (le_of_lt hkr) hd1_pos
      have hre1 : (secp256k1_r : ℤ) * e1 ≤ (secp256k1_r : ℤ) * 2 ^ 383 := mul_le_mul_of_nonneg_left he1_hi (le_of_lt hr_pos)
      calc f1 = k * d1 + (secp256k1_r : ℤ) * e1 := rfl
        _ ≤ (secp256k1_r : ℤ) * d1 + (secp256k1_r : ℤ) * 2 ^ 383 := add_le_add hkd1 hre1
        _ = B1 := by simp only [B1]; ring
    have hf1_lo : -B1 ≤ f1 := by
      have hkd1 : -((secp256k1_r : ℤ) * d1) ≤ k * d1 := le_trans (neg_nonpos.mpr (mul_nonneg (le_of_lt hr_pos) hd1_pos)) (mul_nonneg hk0 hd1_pos)
      have hre1 : -((secp256k1_r : ℤ) * 2 ^ 383) ≤ (secp256k1_r : ℤ) * e1 := by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left he1_lo (le_of_lt hr_pos)
      calc -B1 = -((secp256k1_r : ℤ) * d1) + -((secp256k1_r : ℤ) * 2 ^ 383) := by simp only [B1]; ring
        _ ≤ k * d1 + (secp256k1_r : ℤ) * e1 := add_le_add hkd1 hre1
        _ = f1 := rfl
    have hf2_hi : f2 ≤ B2 := by
      have hkd2 : k * d2 ≤ (secp256k1_r : ℤ) * (-d2) :=
        le_trans (mul_nonpos_of_nonneg_of_nonpos hk0 hd2_neg) (mul_nonneg (le_of_lt hr_pos) (neg_nonneg.mpr hd2_neg))
      have hre2 : (secp256k1_r : ℤ) * e2 ≤ (secp256k1_r : ℤ) * 2 ^ 383 := mul_le_mul_of_nonneg_left he2_hi (le_of_lt hr_pos)
      calc f2 = k * d2 + (secp256k1_r : ℤ) * e2 := rfl
        _ ≤ (secp256k1_r : ℤ) * (-d2) + (secp256k1_r : ℤ) * 2 ^ 383 := add_le_add hkd2 hre2
        _ = B2 := by simp only [B2]; ring
    have hf2_lo : -B2 ≤ f2 := by
      have hkd2 : (secp256k1_r : ℤ) * d2 ≤ k * d2 := mul_le_mul_of_nonpos_right (le_of_lt hkr) hd2_neg
      have hre2 : -((secp256k1_r : ℤ) * 2 ^ 383) ≤ (secp256k1_r : ℤ) * e2 := by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left he2_lo (le_of_lt hr_pos)
      calc -B2 = (secp256k1_r : ℤ) * d2 + -((secp256k1_r : ℤ) * 2 ^ 383) := by simp only [B2]; ring
        _ ≤ k * d2 + (secp256k1_r : ℤ) * e2 := add_le_add hkd2 hre2
        _ = f2 := rfl
    have hk1_num : secp256k1_a1 * (2 ^ 383 + d1) + secp256k1_a2 * (2 ^ 383 - d2) <
        2 ^ 384 * ((secp256k1_a1 + secp256k1_a2) / 2 + 1) := by
      norm_num [d1, d2, secp256k1_g1, secp256k1_g2, secp256k1_r, secp256k1_a1, secp256k1_mb1, secp256k1_a2]
    have hk2_num : secp256k1_mb1 * (2 ^ 383 + d1) + secp256k1_a1 * (2 ^ 383 - d2) <
        2 ^ 384 * (secp256k1_a2 / 2 + 1) := by
      norm_num [d1, d2, secp256k1_g1, secp256k1_g2, secp256k1_r, secp256k1_a1, secp256k1_mb1, secp256k1_a2]
    have hK1_lt : secp256k1_a1 * B1 + secp256k1_a2 * B2 <
        (secp256k1_r : ℤ) * 2 ^ 384 * ((secp256k1_a1 + secp256k1_a2) / 2 + 1) := by
      have h := mul_lt_mul_of_pos_left hk1_num hr_pos
      calc secp256k1_a1 * B1 + secp256k1_a2 * B2
          = (secp256k1_r : ℤ) * (secp256k1_a1 * (2 ^ 383 + d1) + secp256k1_a2 * (2 ^ 383 - d2)) := by simp only [B1, B2]; ring
        _ < (secp256k1_r : ℤ) * (2 ^ 384 * ((secp256k1_a1 + secp256k1_a2) / 2 + 1)) := h
        _ = (secp256k1_r : ℤ) * 2 ^ 384 * ((secp256k1_a1 + secp256k1_a2) / 2 + 1) := by ring
    have hK2_lt : secp256k1_mb1 * B1 + secp256k1_a1 * B2 <
        (secp256k1_r : ℤ) * 2 ^ 384 * (secp256k1_a2 / 2 + 1) := by
      have h := mul_lt_mul_of_pos_left hk2_num hr_pos
      calc secp256k1_mb1 * B1 + secp256k1_a1 * B2
          = (secp256k1_r : ℤ) * (secp256k1_mb1 * (2 ^ 383 + d1) + secp256k1_a1 * (2 ^ 383 - d2)) := by simp only [B1, B2]; ring
        _ < (secp256k1_r : ℤ) * (2 ^ 384 * (secp256k1_a2 / 2 + 1)) := h
        _ = (secp256k1_r : ℤ) * 2 ^ 384 * (secp256k1_a2 / 2 + 1) := by ring
    have hk1_bd : |k1| ≤ (secp256k1_a1 + secp256k1_a2) / 2 := by
      apply int_abs_le_of_mul_lt hM_pos
      · rw [hk1_id]
        have h1 : -(secp256k1_a1 * f1 + secp256k1_a2 * f2) ≤ secp256k1_a1 * B1 + secp256k1_a2 * B2 := by
          have := add_le_add (mul_le_mul_of_nonneg_left hf1_lo ha1_pos) (mul_le_mul_of_nonneg_left hf2_lo ha2_pos)
          linarith
        exact lt_of_le_of_lt h1 hK1_lt
      · rw [hk1_id]
        have h1 : -(secp256k1_a1 * B1 + secp256k1_a2 * B2) ≤ -(secp256k1_a1 * f1 + secp256k1_a2 * f2) := by
          have := add_le_add (mul_le_mul_of_nonneg_left hf1_hi ha1_pos) (mul_le_mul_of_nonneg_left hf2_hi ha2_pos)
          linarith
        exact lt_of_lt_of_le (neg_lt_neg hK1_lt) h1
    have hk2_bd : |k2| ≤ secp256k1_a2 / 2 := by
      apply int_abs_le_of_mul_lt hM_pos
      · rw [hk2_id]
        have h1 : secp256k1_mb1 * f1 - secp256k1_a1 * f2 ≤ secp256k1_mb1 * B1 + secp256k1_a1 * B2 := by
          have ha := mul_le_mul_of_nonneg_left hf1_hi hmb1_pos
          have hb := mul_le_mul_of_nonneg_left hf2_lo ha1_pos
          linarith
        exact lt_of_le_of_lt h1 hK2_lt
      · rw [hk2_id]
        have h1 : -(secp256k1_mb1 * B1 + secp256k1_a1 * B2) ≤ secp256k1_mb1 * f1 - secp256k1_a1 * f2 := by
          have ha := mul_le_mul_of_nonneg_left hf1_lo hmb1_pos
          have hb := mul_le_mul_of_nonneg_left hf2_hi ha1_pos
          linarith
        exact lt_of_lt_of_le (neg_lt_neg hK2_lt) h1
    have hc_k1 : 10 ^ 6 * ((secp256k1_a1 + secp256k1_a2) / 2) < 635386 * 2 ^ 128 := by
      norm_num [secp256k1_a1, secp256k1_a2]
    have hc_k1_128 : (secp256k1_a1 + secp256k1_a2) / 2 < 2 ^ 128 := by
      norm_num [secp256k1_a1, secp256k1_a2]
    have hc_k2 : 10 ^ 6 * (secp256k1_a2 / 2) < 540607 * 2 ^ 128 := by
      norm_num [secp256k1_a2]
    have hc_k2_128 : secp256k1_a2 / 2 < 2 ^ 128 := by
      norm_num [secp256k1_a2]
    exact ⟨hmod, hk1_bd, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk1_bd (by positivity)) hc_k1,
      lt_of_le_of_lt hk1_bd hc_k1_128, hk2_bd,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk2_bd (by positivity)) hc_k2,
      lt_of_le_of_lt hk2_bd hc_k2_128⟩
  · -- Part 2: Hexagonal splitting contrast on secp256k1
    have hhex := (glv_hexagonal_linf_covering_radius_proof
      (by norm_num [secp256k1_a1] : 0 < secp256k1_a1)
      (by norm_num [secp256k1_mb1] : 0 < secp256k1_mb1)
      (by rwa [hsecp_r]) (by rwa [hsecp_r])).2.1
    intro k
    rcases hhex k with ⟨k1, k2, hmod, hbd⟩
    rw [hsecp_r] at hmod
    rw [hsecp_a2] at hbd
    have hc : 10 ^ 6 * (secp256k1_a2 / 2) < 540607 * 2 ^ 128 := by norm_num [secp256k1_a2]
    exact ⟨k1, k2, hmod, hbd, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd (by positivity)) hc⟩
  · -- Part 3: BLS12-381
    have hr : bls12_381_x ^ 2 + bls12_381_x * bls12_381_y + bls12_381_y ^ 2 = (bls12_381_r : ℤ) := by
      norm_num [bls12_381_x, bls12_381_y, bls12_381_r]
    have hxy : bls12_381_x - bls12_381_y * (bls12_381_lam : ℤ) ≡ 0 [ZMOD (bls12_381_r : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]; refine ⟨0, ?_⟩
      norm_num [bls12_381_x, bls12_381_y, bls12_381_lam]
    have hlam : (bls12_381_lam : ℤ) ^ 2 + (bls12_381_lam : ℤ) + 1 ≡ 0 [ZMOD (bls12_381_r : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]; refine ⟨1, ?_⟩
      norm_num [bls12_381_lam, bls12_381_r]
    have hhex := (glv_hexagonal_linf_covering_radius_proof
      (by norm_num [bls12_381_x] : 0 < bls12_381_x)
      (by norm_num [bls12_381_y] : 0 < bls12_381_y)
      (by rwa [hr]) (by rwa [hr])).2.1
    exact ⟨hr, fun k => by rcases hhex k with ⟨k1, k2, hm, hb⟩; rw [hr] at hm; exact ⟨k1, k2, hm, hb⟩⟩
  · -- Part 4: Pallas
    have hr : pallas_x ^ 2 + pallas_x * pallas_y + pallas_y ^ 2 = (pallas_r : ℤ) := by
      norm_num [pallas_x, pallas_y, pallas_r]
    have hxy : pallas_x - pallas_y * (pallas_lam : ℤ) ≡ 0 [ZMOD (pallas_r : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨-88244855925979294593813989187869077937, ?_⟩
      norm_num [pallas_x, pallas_y, pallas_lam, pallas_r]
    have hlam : (pallas_lam : ℤ) ^ 2 + (pallas_lam : ℤ) + 1 ≡ 0 [ZMOD (pallas_r : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨23361463792169918576339339883876448997041823824123177623393689296481826024979, ?_⟩
      norm_num [pallas_lam, pallas_r]
    have hsat : (1 - 1 / (10 : ℝ) ^ 25) * ((pallas_r : ℝ) / 3) < ((pallas_x + pallas_y : ℝ) / 2) ^ 2 := by
      norm_num [pallas_x, pallas_y, pallas_r]
    have hhex := (glv_hexagonal_linf_covering_radius_proof
      (by norm_num [pallas_x] : 0 < pallas_x)
      (by norm_num [pallas_y] : 0 < pallas_y)
      (by rwa [hr]) (by rwa [hr])).2.1
    exact ⟨hr, hsat, fun k => by rcases hhex k with ⟨k1, k2, hm, hb⟩; rw [hr] at hm; exact ⟨k1, k2, hm, hb⟩⟩
  · -- Part 5: Vesta
    have hr : vesta_x ^ 2 + vesta_x * vesta_y + vesta_y ^ 2 = (vesta_r : ℤ) := by
      norm_num [vesta_x, vesta_y, vesta_r, pallas_p]
    have hxy : vesta_x - vesta_y * (vesta_lam : ℤ) ≡ 0 [ZMOD (vesta_r : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨-28855319743320701602732952904011762361, ?_⟩
      norm_num [vesta_x, vesta_y, vesta_lam, vesta_r, pallas_p]
    have hlam : (vesta_lam : ℤ) ^ 2 + (vesta_lam : ℤ) + 1 ≡ 0 [ZMOD (vesta_r : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨2497888432470024188034301542902241817528915932957614268571147176886305145963, ?_⟩
      norm_num [vesta_lam, vesta_r, pallas_p]
    have hsat : (1 - 1 / (10 : ℝ) ^ 25) * ((vesta_r : ℝ) / 3) < ((vesta_x + vesta_y : ℝ) / 2) ^ 2 := by
      norm_num [vesta_x, vesta_y, vesta_r, pallas_p]
    have hhex := (glv_hexagonal_linf_covering_radius_proof
      (by norm_num [vesta_x] : 0 < vesta_x)
      (by norm_num [vesta_y] : 0 < vesta_y)
      (by rwa [hr]) (by rwa [hr])).2.1
    exact ⟨hr, hsat, fun k => by rcases hhex k with ⟨k1, k2, hm, hb⟩; rw [hr] at hm; exact ⟨k1, k2, hm, hb⟩⟩

end J0CompleteGLV
