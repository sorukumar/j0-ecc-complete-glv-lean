/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import J0CompleteGLV.Defs

/-!
# Complete Projective Elliptic-Curve Formulas and Horner Base-3 Evaluation (Theorems 1–3)

Proves:
- Theorem 1 (`cross_product_5m_block_and_complete_add_proof`): exact 5M cross-product polynomial
  identity and completeness of Aranha–Barreto's 11M homogeneous and 10M mixed short Weierstrass
  addition on curves without rational 2-torsion.
- Theorem 2 (`complete_3isogeny_tripling_and_doubling_j0_proof`): completeness and exact group-law
  equality of the 2S+3M 3-isogeny `ψ_b`, 4S+6M tripling `ι ∘ ψ_{-27b} ∘ ψ_b`, and 4M+4S doubling
  on all `j = 0` curves `y² = x³ + b` (`b ≠ 0`, `char(K) ≠ 2, 3`).
- Theorem 3 (`complete_tau_map_and_horner_eval_proof`): well-definedness and group-endomorphism
  properties of `ω` and `τ = θ ∘ ψ_b = 1 - ω`, plus exact correctness of Horner base-3 Algorithm 1.
-/

@[expose] public section

open scoped WeierstrassCurve.Projective
open WeierstrassCurve

namespace J0CompleteGLV

private lemma fin3_val0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma fin3_val1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma fin3_val2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private abbrev mkProj {K : Type*} [Field K] {W : WeierstrassCurve.Projective K}
    {P : Fin 3 → K} (h : W.Nonsingular P) : W.Point :=
  WeierstrassCurve.Projective.Point.mk (show W.NonsingularLift ⟦P⟧ from h)

/-! ## Helper Lemmas for Short Weierstrass Curves `shortW a b` -/

lemma shortW_equation_iff {R : Type*} [CommRing R] (a b : R) (P : Fin 3 → R) :
    (shortW a b).Equation P ↔ P 1 ^ 2 * P 2 = P 0 ^ 3 + a * P 0 * P 2 ^ 2 + b * P 2 ^ 3 := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

lemma shortW_affine_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortW a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

lemma shortW_negY {R : Type*} [CommRing R] (a b x y : R) :
    (shortW a b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

lemma shortW_addX {R : Type*} [CommRing R] (a b x1 x2 l : R) :
    (shortW a b).toAffine.addX x1 x2 l = l ^ 2 - x1 - x2 := by
  simp [WeierstrassCurve.Affine.addX]

lemma shortW_addY {R : Type*} [CommRing R] (a b x1 x2 y1 l : R) :
    (shortW a b).toAffine.addY x1 x2 y1 l = l * (x1 - (l ^ 2 - x1 - x2)) - y1 := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, shortW_negY, shortW_addX]
  ring

lemma ne_zero_of_mul_small {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (4 : K) ≠ 0 ∧ (6 : K) ≠ 0 ∧ (8 : K) ≠ 0 ∧ (9 : K) ≠ 0 ∧ (27 : K) ≠ 0 ∧ (729 : K) ≠ 0 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by ring
    rw [this]; exact mul_ne_zero h2 h3
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2 h4
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by ring
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 9 := by ring
    rw [this]; exact mul_ne_zero h3 h9
  have h729 : (729 : K) ≠ 0 := by
    have : (729 : K) = 27 * 27 := by ring
    rw [this]; exact mul_ne_zero h27 h27
  exact ⟨h4, h6, h8, h9, h27, h729⟩

lemma shortW_disc_ne_zero_of_no2 {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {a b : K}
    (hno2 : ∀ x : K, x ^ 3 + a * x + b ≠ 0) : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  have ⟨_, _, _, _, h27, _⟩ := ne_zero_of_mul_small h2 h3
  intro hΔ
  by_cases ha : a = 0
  · have hb2 : b ^ 2 = 0 := by
      have : (27 : K) * b ^ 2 = 0 := by rw [ha] at hΔ; linear_combination hΔ
      exact (mul_eq_zero.mp this).resolve_left h27
    have hb : b = 0 := eq_zero_of_pow_eq_zero hb2
    have := hno2 0
    simp [ha, hb] at this
  · have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
    have hroot : (-3 * b / (2 * a)) ^ 3 + a * (-3 * b / (2 * a)) + b = 0 := by
      field_simp [h2a]
      linear_combination -b * hΔ
    exact hno2 (-3 * b / (2 * a)) hroot

lemma shortW_nonsingular_of_eq {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (_h3 : (3 : K) ≠ 0) {a b : K}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {P : Fin 3 → K}
    (heq : (shortW a b).Equation P) (hnz : P 0 ≠ 0 ∨ P 1 ≠ 0 ∨ P 2 ≠ 0) :
    (shortW a b).Nonsingular P := by
  rw [WeierstrassCurve.Projective.nonsingular_iff]
  refine ⟨heq, ?_⟩
  by_cases hZ : P 2 = 0
  · have hX : P 0 = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero heq hZ
    have hY : P 1 ≠ 0 := by
      rcases hnz with h | h | h
      · exact absurd hX h
      · exact h
      · exact absurd hZ h
    right; right
    simp [hX, hZ, pow_ne_zero 2 hY]
  · by_contra hsing
    push Not at hsing
    rcases hsing with ⟨h1, h2', _⟩
    have hY0 : P 1 = 0 := by
      have : 2 * P 1 * P 2 = 0 := by
        change 2 * P 1 * P 2 + 0 * P 0 * P 2 + 0 * P 2 ^ 2 = 0 at h2'
        linear_combination h2'
      rcases mul_eq_zero.mp this with h2y | hZ0
      · exact (mul_eq_zero.mp h2y).resolve_left h2
      · exact absurd hZ0 hZ
    have heq' := (shortW_equation_iff a b P).mp heq
    set x := P 0 / P 2
    have hx3 : x ^ 3 + a * x + b = 0 := by
      simp only [x]; field_simp [hZ]
      rw [hY0] at heq'; linear_combination -heq'
    have hdx : 3 * x ^ 2 + a = 0 := by
      simp only [x]; field_simp [hZ]
      change 0 * P 1 * P 2 - (3 * P 0 ^ 2 + 2 * 0 * P 0 * P 2 + a * P 2 ^ 2) = 0 at h1
      linear_combination -h1
    have ha : a = -(3 * x ^ 2) := by linear_combination hdx
    have hb : b = 2 * x ^ 3 := by linear_combination hx3 - x * hdx
    apply hΔ
    rw [ha, hb]; ring

lemma shortW_nonsingular_nz {K : Type*} [Field K] {a b : K} {P : Fin 3 → K}
    (hP : (shortW a b).Nonsingular P) : P 0 ≠ 0 ∨ P 1 ≠ 0 ∨ P 2 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  rw [WeierstrassCurve.Projective.nonsingular_iff] at hP
  rcases hP.2 with h | h | h <;> simp [h0, h1, h2] at h

lemma proj_decomp {K : Type*} [Field K] {a b : K} {P : Fin 3 → K}
    (hP : (shortW a b).Nonsingular P) :
    (P 2 = 0 ∧ P 1 ≠ 0 ∧ P = P 1 • ![0, 1, 0]) ∨
    (P 2 ≠ 0 ∧ P = P 2 • ![P 0 / P 2, P 1 / P 2, 1] ∧
      (P 1 / P 2) ^ 2 = (P 0 / P 2) ^ 3 + a * (P 0 / P 2) + b) := by
  by_cases hZ : P 2 = 0
  · left
    have hX : P 0 = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero hP.1 hZ
    have hnz := shortW_nonsingular_nz hP
    have hY : P 1 ≠ 0 := by
      rcases hnz with h | h | h
      · exact absurd hX h
      · exact h
      · exact absurd hZ h
    refine ⟨hZ, hY, ?_⟩
    ext i; fin_cases i <;> simp [hX, hZ]
  · right
    refine ⟨hZ, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hZ]
    · have heq := (shortW_equation_iff a b P).mp hP.1
      field_simp [hZ]
      linear_combination heq

lemma proj_point_eq_of_toAffine {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Projective K} {P Q : W.Point}
    (h : WeierstrassCurve.Projective.Point.toAffineAddEquiv W P =
      WeierstrassCurve.Projective.Point.toAffineAddEquiv W Q) : P = Q :=
  (WeierstrassCurve.Projective.Point.toAffineAddEquiv W).injective h

lemma proj_toAffine_mk_zero {K : Type*} [Field K] {W : WeierstrassCurve.Projective K}
    {P : Fin 3 → K} (hP : W.NonsingularLift ⟦P⟧) (hZ : P 2 = 0) :
    WeierstrassCurve.Projective.Point.toAffineLift ⟨hP⟩ = 0 :=
  WeierstrassCurve.Projective.Point.toAffineLift_of_Z_eq_zero hP hZ

lemma proj_toAffine_mk_some {K : Type*} [Field K] {W : WeierstrassCurve.Projective K}
    {P : Fin 3 → K} (hP : W.NonsingularLift ⟦P⟧) (hZ : P 2 ≠ 0) :
    WeierstrassCurve.Projective.Point.toAffineLift ⟨hP⟩ =
      WeierstrassCurve.Affine.Point.some (P 0 / P 2) (P 1 / P 2)
        ((WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hZ).mp hP) :=
  WeierstrassCurve.Projective.Point.toAffineLift_of_Z_ne_zero hZ

lemma affine_some_eq_iff {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {x1 y1 x2 y2 : K} {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2} :
    WeierstrassCurve.Affine.Point.some x1 y1 h1 =
      WeierstrassCurve.Affine.Point.some x2 y2 h2 ↔ x1 = x2 ∧ y1 = y2 :=
  (WeierstrassCurve.Affine.Point.some.injEq x1 y1 h1 x2 y2 h2).to_iff

lemma smul_nz_iff {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (P : Fin 3 → K) :
    ((u • P) 0 ≠ 0 ∨ (u • P) 1 ≠ 0 ∨ (u • P) 2 ≠ 0) ↔ (P 0 ≠ 0 ∨ P 1 ≠ 0 ∨ P 2 ≠ 0) := by
  constructor
  · rintro (h | h | h)
    · left; exact right_ne_zero_of_mul h
    · right; left; exact right_ne_zero_of_mul h
    · right; right; exact right_ne_zero_of_mul h
  · rintro (h | h | h)
    · left; exact mul_ne_zero hu h
    · right; left; exact mul_ne_zero hu h
    · right; right; exact mul_ne_zero hu h

/-! ## Theorem 1: 5M Cross-Product Block & Complete 11M/10M Addition -/

lemma crossBlock5M_eq {R : Type*} [CommRing R] (A B C D E F : R) :
    crossBlock5M A B C D E F = ![A * B - C * D, E * D + F * B, C * F + A * E] := by
  ext i; fin_cases i <;> simp [crossBlock5M] <;> ring

lemma completeAdd5M_smul_left {R : Type*} [CommRing R] (a b u : R) (P Q : Fin 3 → R) :
    completeAdd5M a b (u • P) Q = (u ^ 2) • completeAdd5M a b P Q := by
  simp only [completeAdd5M, crossBlock5M_eq]
  ext i; fin_cases i <;> simp <;> ring

lemma completeAdd5M_smul_right {R : Type*} [CommRing R] (a b u : R) (P Q : Fin 3 → R) :
    completeAdd5M a b P (u • Q) = (u ^ 2) • completeAdd5M a b P Q := by
  simp only [completeAdd5M, crossBlock5M_eq]
  ext i; fin_cases i <;> simp <;> ring

lemma completeMixedAdd5M_eq {R : Type*} [CommRing R] (a b : R) (P : Fin 3 → R) (x2 y2 : R) :
    completeMixedAdd5M a b P x2 y2 = completeAdd5M a b P ![x2, y2, 1] := by
  simp only [completeMixedAdd5M, completeAdd5M, crossBlock5M_eq]
  ext i; fin_cases i <;> simp <;> ring

private lemma completeAdd5M_affine_complete {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b : K)
    (hno2 : ∀ x : K, x ^ 3 + a * x + b ≠ 0)
    (x1 y1 x2 y2 : K)
    (h1 : (shortW a b).Nonsingular ![x1, y1, 1])
    (h2p : (shortW a b).Nonsingular ![x2, y2, 1]) :
    let R := completeAdd5M a b ![x1, y1, 1] ![x2, y2, 1]
    (R 0 ≠ 0 ∨ R 1 ≠ 0 ∨ R 2 ≠ 0) ∧
    ∃ hR : (shortW a b).NonsingularLift ⟦R⟧,
      WeierstrassCurve.Projective.Point.mk hR =
        WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦![x1, y1, 1]⟧ from h1) +
        WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦![x2, y2, 1]⟧ from h2p) := by
  have hΔ := shortW_disc_ne_zero_of_no2 h2 h3 hno2
  have ⟨_, _, h8, _, _, _⟩ := ne_zero_of_mul_small h2 h3
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := by
    have := (shortW_equation_iff a b ![x1, y1, 1]).mp h1.1
    simp only [fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one] at this; exact this
  have heq2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b := by
    have := (shortW_equation_iff a b ![x2, y2, 1]).mp h2p.1
    simp only [fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one] at this; exact this
  have hy1 : y1 ≠ 0 := fun h => hno2 x1 (by linear_combination -heq1 + h * y1)
  have hy2 : y2 ≠ 0 := fun h => hno2 x2 (by linear_combination -heq2 + h * y2)
  set R := completeAdd5M a b ![x1, y1, 1] ![x2, y2, 1]
  have hR0 : R 0 = (x1 * y2 + x2 * y1) * (y1 * y2 - a * (x1 + x2) - 3 * b) -
      (y1 + y2) * (a * (x1 * x2 - a) + 3 * b * (x1 + x2)) := by
    simp only [R, completeAdd5M, crossBlock5M_eq, fin3_val0, fin3_val1, fin3_val2]; ring
  have hR1 : R 1 = (3 * x1 * x2 + a) * (a * (x1 * x2 - a) + 3 * b * (x1 + x2)) +
      (y1 * y2 + a * (x1 + x2) + 3 * b) * (y1 * y2 - a * (x1 + x2) - 3 * b) := by
    simp only [R, completeAdd5M, crossBlock5M_eq, fin3_val0, fin3_val1, fin3_val2]; ring
  have hR2 : R 2 = (y1 + y2) * (y1 * y2 + a * (x1 + x2) + 3 * b) +
      (x1 * y2 + x2 * y1) * (3 * x1 * x2 + a) := by
    simp only [R, completeAdd5M, crossBlock5M_eq, fin3_val0, fin3_val1, fin3_val2]; ring
  have ha1 : (shortW a b).toAffine.Nonsingular x1 y1 :=
    (WeierstrassCurve.Projective.nonsingular_some x1 y1).mp h1
  have ha2 : (shortW a b).toAffine.Nonsingular x2 y2 :=
    (WeierstrassCurve.Projective.nonsingular_some x2 y2).mp h2p
  by_cases hx : x1 = x2
  · subst hx
    have hy_cases : y1 = y2 ∨ y1 = -y2 := by
      have : (y1 - y2) * (y1 + y2) = 0 := by linear_combination heq1 - heq2
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hy_cases with rfl | rfl
    · -- Case P = Q (doubling)
      have hZ_val : R 2 = 8 * y1 ^ 3 := by
        rw [hR2]; linear_combination -6 * y1 * heq1
      have hZ_nz : R 2 ≠ 0 := by rw [hZ_val]; exact mul_ne_zero h8 (pow_ne_zero 3 hy1)
      have h2y : 2 * y1 ≠ 0 := mul_ne_zero h2 hy1
      have hxy : ¬(x1 = x1 ∧ y1 = (shortW a b).toAffine.negY x1 y1) := by
        rw [shortW_negY]; rintro ⟨_, h⟩; exact h2y (by linear_combination h)
      have hns_sum := WeierstrassCurve.Affine.nonsingular_add ha1 ha1 hxy
      set l := (shortW a b).toAffine.slope x1 x1 y1 y1
      have hl : l = (3 * x1 ^ 2 + a) / (2 * y1) := by
        simp only [l]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [shortW_negY]; intro h; exact h2y (by linear_combination h))]
        simp only [shortW_negY]; ring
      have hX_val : R 0 = (shortW a b).toAffine.addX x1 x1 l * R 2 := by
        rw [hR0, hZ_val, shortW_addX, hl]
        have hstep : ((3 * x1 ^ 2 + a) / (2 * y1)) ^ 2 - x1 - x1 =
            ((3 * x1 ^ 2 + a) ^ 2 - 8 * x1 * y1 ^ 2) / (4 * y1 ^ 2) := by field_simp [h2y]; ring
        rw [hstep]
        have hmul : ((3 * x1 ^ 2 + a) ^ 2 - 8 * x1 * y1 ^ 2) / (4 * y1 ^ 2) * (8 * y1 ^ 3) =
            2 * y1 * ((3 * x1 ^ 2 + a) ^ 2 - 8 * x1 * y1 ^ 2) := by field_simp [h2y]; ring
        rw [hmul]; linear_combination 18 * x1 * y1 * heq1
      have hY_val : R 1 = (shortW a b).toAffine.addY x1 x1 y1 l * R 2 := by
        rw [hR1, hZ_val, shortW_addY, hl]
        have hmul : ((3 * x1 ^ 2 + a) / (2 * y1) * (x1 - (((3 * x1 ^ 2 + a) / (2 * y1)) ^ 2 - x1 - x1)) - y1) *
            (8 * y1 ^ 3) = (3 * x1 ^ 2 + a) * (12 * x1 * y1 ^ 2 - (3 * x1 ^ 2 + a) ^ 2) - 8 * y1 ^ 4 := by
          field_simp [h2y]; ring
        rw [hmul]; linear_combination (-3 * a * x1 + 9 * b - 27 * x1 ^ 3 + 9 * y1 ^ 2) * heq1
      have hReq : (shortW a b).Equation R := by
        have heq_aff := (shortW_affine_equation_iff a b _ _).mp hns_sum.1
        rw [shortW_equation_iff, hX_val, hY_val]
        linear_combination R 2 ^ 3 * heq_aff
      have hRns : (shortW a b).Nonsingular R := shortW_nonsingular_of_eq h2 h3 hΔ hReq (Or.inr (Or.inr hZ_nz))
      refine ⟨Or.inr (Or.inr hZ_nz), hRns, ?_⟩
      apply proj_point_eq_of_toAffine
      rw [map_add]
      change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hRns) =
        WeierstrassCurve.Projective.Point.toAffineLift (mkProj h1) +
        WeierstrassCurve.Projective.Point.toAffineLift (mkProj h2p)
      rw [proj_toAffine_mk_some hRns hZ_nz, WeierstrassCurve.Projective.Point.toAffineLift_some h1,
        WeierstrassCurve.Affine.Point.add_some hxy, affine_some_eq_iff]
      exact ⟨(div_eq_iff hZ_nz).mpr hX_val, (div_eq_iff hZ_nz).mpr hY_val⟩
    · -- Case Q = -P (y1 = -y2)
      have hX0 : R 0 = 0 := by rw [hR0]; ring
      have hZ0 : R 2 = 0 := by rw [hR2]; ring
      have h2y2 : 2 * y2 ≠ 0 := mul_ne_zero h2 hy2
      have hxy2 : ¬(x1 = x1 ∧ y2 = (shortW a b).toAffine.negY x1 y2) := by
        rw [shortW_negY]; rintro ⟨_, h⟩; exact h2y2 (by linear_combination h)
      have hns2 := WeierstrassCurve.Affine.nonsingular_add ha2 ha2 hxy2
      have heq2P := (shortW_affine_equation_iff a b _ _).mp hns2.1
      set l2 := (shortW a b).toAffine.slope x1 x1 y2 y2
      have hl2 : l2 = (3 * x1 ^ 2 + a) / (2 * y2) := by
        simp only [l2]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [shortW_negY]; intro h; exact h2y2 (by linear_combination h))]
        simp only [shortW_negY]; ring
      set y2P := (shortW a b).toAffine.addY x1 x1 y2 l2
      have hy2P_nz : y2P ≠ 0 := fun h => hno2 ((shortW a b).toAffine.addX x1 x1 l2) (by linear_combination -heq2P + h * y2P)
      have hY_val : R 1 = 8 * y2 ^ 3 * y2P := by
        rw [hR1]; simp only [y2P, shortW_addY, hl2]
        have hmul : 8 * y2 ^ 3 * ((3 * x1 ^ 2 + a) / (2 * y2) *
            (x1 - (((3 * x1 ^ 2 + a) / (2 * y2)) ^ 2 - x1 - x1)) - y2) =
            (3 * x1 ^ 2 + a) * (12 * x1 * y2 ^ 2 - (3 * x1 ^ 2 + a) ^ 2) - 8 * y2 ^ 4 := by
          field_simp [h2y2]; ring
        rw [hmul]; linear_combination (-3 * a * x1 + 9 * b - 27 * x1 ^ 3 + 9 * y2 ^ 2) * heq2
      have hY_nz : R 1 ≠ 0 := by rw [hY_val]; exact mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 3 hy2)) hy2P_nz
      have hReq : (shortW a b).Equation R := by rw [shortW_equation_iff, hX0, hZ0]; ring
      have hRns : (shortW a b).Nonsingular R := shortW_nonsingular_of_eq h2 h3 hΔ hReq (Or.inr (Or.inl hY_nz))
      refine ⟨Or.inr (Or.inl hY_nz), hRns, ?_⟩
      apply proj_point_eq_of_toAffine
      rw [map_add]
      change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hRns) =
        WeierstrassCurve.Projective.Point.toAffineLift (mkProj h1) +
        WeierstrassCurve.Projective.Point.toAffineLift (mkProj h2p)
      rw [proj_toAffine_mk_zero hRns hZ0, WeierstrassCurve.Projective.Point.toAffineLift_some h1,
        WeierstrassCurve.Projective.Point.toAffineLift_some h2p,
        WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortW_negY])]
  · -- Case x1 ≠ x2
    have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    have hxy : ¬(x1 = x2 ∧ y1 = (shortW a b).toAffine.negY x2 y2) := fun h => hx h.1
    have ha2_neg : (shortW a b).toAffine.Nonsingular x2 (-y2) := by
      have := (WeierstrassCurve.Affine.nonsingular_neg x2 y2).mpr ha2
      rwa [shortW_negY] at this
    have hxy_m : ¬(x1 = x2 ∧ y1 = (shortW a b).toAffine.negY x2 (-y2)) := fun h => hx h.1
    have hns_sub := WeierstrassCurve.Affine.nonsingular_add ha1 ha2_neg hxy_m
    have heq_sub := (shortW_affine_equation_iff a b _ _).mp hns_sub.1
    set lm := (shortW a b).toAffine.slope x1 x2 y1 (-y2)
    have hlm : lm = (y1 + y2) / (x1 - x2) := by
      simp only [lm, WeierstrassCurve.Affine.slope_of_X_ne hx]; ring
    set ym := (shortW a b).toAffine.addY x1 x2 y1 lm
    have hym_nz : ym ≠ 0 := fun h => hno2 ((shortW a b).toAffine.addX x1 x2 lm) (by linear_combination -heq_sub + h * ym)
    have hZ_val : R 2 = -(x1 - x2) ^ 3 * ym := by
      rw [hR2]; simp only [ym, shortW_addY, hlm]
      have hmul : -(x1 - x2) ^ 3 * ((y1 + y2) / (x1 - x2) *
          (x1 - (((y1 + y2) / (x1 - x2)) ^ 2 - x1 - x2)) - y1) =
          -((y1 + y2) * ((x1 - x2) ^ 2 * (2 * x1 + x2) - (y1 + y2) ^ 2) - y1 * (x1 - x2) ^ 3) := by
        field_simp [hdx]; ring
      rw [hmul]; linear_combination (-y1 - 2 * y2) * heq1 + (-2 * y1 - y2) * heq2
    have hZ_nz : R 2 ≠ 0 := by
      rw [hZ_val]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hdx)) hym_nz
    have hns_sum := WeierstrassCurve.Affine.nonsingular_add ha1 ha2 hxy
    set lp := (shortW a b).toAffine.slope x1 x2 y1 y2
    have hlp : lp = (y1 - y2) / (x1 - x2) := WeierstrassCurve.Affine.slope_of_X_ne hx
    have hX_val : R 0 = (shortW a b).toAffine.addX x1 x2 lp * R 2 := by
      rw [hR0, hR2, shortW_addX, hlp]; field_simp [hdx]
      linear_combination
        (-a * x1 * y1 - a * x1 * y2 - 2 * a * x2 * y1 + 3 * a * x2 * y2 - 3 * b * y1 + 2 * b * y2
          - 3 * x1 ^ 2 * x2 * y2 - 3 * x1 * x2 ^ 2 * y1 + 3 * x1 * x2 ^ 2 * y2 + 2 * x2 ^ 3 * y2
          - y1 ^ 2 * y2 + y1 * y2 ^ 2 + y2 ^ 3) * heq1 +
        (4 * a * x1 * y1 - a * x1 * y2 - a * x2 * y1 - a * x2 * y2 + 3 * b * y1 - 2 * b * y2
          + 3 * x1 ^ 3 * y1 + x1 ^ 3 * y2 + 3 * x1 ^ 2 * x2 * y1 - 3 * x1 ^ 2 * x2 * y2
          - 3 * x1 * x2 ^ 2 * y1 - y1 * y2 ^ 2) * heq2
    have hY_val : R 1 = (shortW a b).toAffine.addY x1 x2 y1 lp * R 2 := by
      rw [hR1, hR2, shortW_addY, hlp]; field_simp [hdx]
      linear_combination
        (a ^ 2 * x1 ^ 2 + 2 * a ^ 2 * x1 * x2 + 4 * a * b * x1 + 2 * a * b * x2
          + 6 * a * x1 ^ 2 * x2 ^ 2 + 4 * a * x1 * x2 ^ 3 + a * x1 * y1 ^ 2 - 5 * a * x1 * y2 ^ 2
          - 4 * a * x2 ^ 4 + 2 * a * x2 * y1 ^ 2 - 5 * a * x2 * y1 * y2 + 3 * a * x2 * y2 ^ 2
          + 3 * b ^ 2 + 12 * b * x1 * x2 ^ 2 - 6 * b * x2 ^ 3 + 3 * b * y1 ^ 2 - 5 * b * y1 * y2
          - 2 * b * y2 ^ 2 + 9 * x1 ^ 2 * x2 ^ 4 + 3 * x1 ^ 2 * x2 * y1 * y2 - 15 * x1 ^ 2 * x2 * y2 ^ 2
          - 6 * x1 * x2 ^ 5 + 3 * x1 * x2 ^ 2 * y1 ^ 2 - 6 * x1 * x2 ^ 2 * y1 * y2
          + 15 * x1 * x2 ^ 2 * y2 ^ 2 - 2 * x2 ^ 3 * y1 * y2 - 2 * x2 ^ 3 * y2 ^ 2
          + y1 ^ 3 * y2 - 2 * y1 ^ 2 * y2 ^ 2 + 2 * y2 ^ 4) * heq1 +
        (-5 * a ^ 2 * x1 ^ 2 + 3 * a ^ 2 * x1 * x2 - a ^ 2 * x2 ^ 2 - 7 * a * b * x1 + a * b * x2
          - a * x1 ^ 4 - 14 * a * x1 ^ 3 * x2 + 9 * a * x1 ^ 2 * x2 ^ 2 + 5 * a * x1 * y1 * y2
          - a * x2 * y2 ^ 2 - 3 * b ^ 2 + 6 * b * x1 ^ 3 - 27 * b * x1 ^ 2 * x2 + 15 * b * x1 * x2 ^ 2
          + 5 * b * y1 * y2 - b * y2 ^ 2 - 9 * x1 ^ 5 * x2 + 6 * x1 ^ 4 * x2 ^ 2 + 2 * x1 ^ 3 * y1 * y2
          + 2 * x1 ^ 3 * y2 ^ 2 + 6 * x1 ^ 2 * x2 * y1 * y2 - 3 * x1 ^ 2 * x2 * y2 ^ 2
          - 3 * x1 * x2 ^ 2 * y1 * y2 - y1 * y2 ^ 3) * heq2
    have hReq : (shortW a b).Equation R := by
      have heq_aff := (shortW_affine_equation_iff a b _ _).mp hns_sum.1
      rw [shortW_equation_iff, hX_val, hY_val]
      linear_combination R 2 ^ 3 * heq_aff
    have hRns : (shortW a b).Nonsingular R := shortW_nonsingular_of_eq h2 h3 hΔ hReq (Or.inr (Or.inr hZ_nz))
    refine ⟨Or.inr (Or.inr hZ_nz), hRns, ?_⟩
    apply proj_point_eq_of_toAffine
    rw [map_add]
    change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hRns) =
      WeierstrassCurve.Projective.Point.toAffineLift (mkProj h1) +
      WeierstrassCurve.Projective.Point.toAffineLift (mkProj h2p)
    rw [proj_toAffine_mk_some hRns hZ_nz, WeierstrassCurve.Projective.Point.toAffineLift_some h1,
      WeierstrassCurve.Projective.Point.toAffineLift_some h2p,
      WeierstrassCurve.Affine.Point.add_some hxy, affine_some_eq_iff]
    exact ⟨(div_eq_iff hZ_nz).mpr hX_val, (div_eq_iff hZ_nz).mpr hY_val⟩

lemma completeAdd5M_complete {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b : K)
    (hno2 : ∀ x : K, x ^ 3 + a * x + b ≠ 0)
    (P Q : Fin 3 → K) (hP : (shortW a b).Nonsingular P) (hQ : (shortW a b).Nonsingular Q) :
    let R := completeAdd5M a b P Q
    (R 0 ≠ 0 ∨ R 1 ≠ 0 ∨ R 2 ≠ 0) ∧
    ∃ hR : (shortW a b).NonsingularLift ⟦R⟧,
      WeierstrassCurve.Projective.Point.mk hR =
        WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦P⟧ from hP) +
        WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦Q⟧ from hQ) := by
  classical
  rcases proj_decomp hP with ⟨hPZ, hPY, hPeq⟩ | ⟨hPZ, hPeq, hPcurve⟩ <;>
  rcases proj_decomp hQ with ⟨hQZ, hQY, hQeq⟩ | ⟨hQZ, hQeq, hQcurve⟩
  · -- O + O
    have hR : completeAdd5M a b P Q = (P 1 ^ 2 * Q 1 ^ 2) • ![0, 1, 0] := by
      conv_lhs => rw [hPeq, hQeq]
      rw [completeAdd5M_smul_left, completeAdd5M_smul_right, smul_smul]
      have h00 : completeAdd5M a b ![0, 1, 0] ![0, 1, 0] = ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [completeAdd5M, crossBlock5M_eq]
      rw [h00]
    have hu : P 1 ^ 2 * Q 1 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hPY) (pow_ne_zero 2 hQY)
    have hRns : (shortW a b).Nonsingular (completeAdd5M a b P Q) := by
      rw [hR]; exact (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mpr
        WeierstrassCurve.Projective.nonsingular_zero
    refine ⟨by rw [hR, smul_nz_iff hu]; exact Or.inr (Or.inl one_ne_zero), hRns, ?_⟩
    apply proj_point_eq_of_toAffine; rw [map_add]
    change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hRns) =
      WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP) + WeierstrassCurve.Projective.Point.toAffineLift (mkProj hQ)
    rw [proj_toAffine_mk_zero hRns (by rw [hR]; simp), proj_toAffine_mk_zero hP hPZ,
      proj_toAffine_mk_zero hQ hQZ, zero_add]
  · -- O + Q
    set x2 := Q 0 / Q 2; set y2 := Q 1 / Q 2
    have hy2 : y2 ≠ 0 := fun h => hno2 x2 (by linear_combination -hQcurve + h * y2)
    have hR : completeAdd5M a b P Q = (P 1 ^ 2 * Q 2 ^ 2 * y2) • ![x2, y2, 1] := by
      conv_lhs => rw [hPeq, hQeq]
      rw [completeAdd5M_smul_left, completeAdd5M_smul_right, smul_smul]
      have hbase : completeAdd5M a b ![0, 1, 0] ![x2, y2, 1] = y2 • ![x2, y2, 1] := by
        ext i; fin_cases i <;> (dsimp [completeAdd5M, crossBlock5M]; ring)
      rw [hbase, smul_smul]
    have hu : P 1 ^ 2 * Q 2 ^ 2 * y2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hPY) (pow_ne_zero 2 hQZ)) hy2
    have hQ' : (shortW a b).Nonsingular ![x2, y2, 1] :=
      (WeierstrassCurve.Projective.nonsingular_smul _ hQZ.isUnit).mp (hQeq ▸ hQ)
    have hRns : (shortW a b).Nonsingular (completeAdd5M a b P Q) := by
      rw [hR]; exact (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mpr hQ'
    refine ⟨by rw [hR, smul_nz_iff hu]; exact Or.inr (Or.inr one_ne_zero), hRns, ?_⟩
    apply proj_point_eq_of_toAffine; rw [map_add]
    change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hRns) =
      WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP) + WeierstrassCurve.Projective.Point.toAffineLift (mkProj hQ)
    rw [proj_toAffine_mk_zero hP hPZ, zero_add]
    have hRQ : completeAdd5M a b P Q ≈ Q := by
      conv_lhs => rw [hR]
      conv_rhs => rw [hQeq]
      exact (WeierstrassCurve.Projective.smul_equiv_smul _ _ hu.isUnit hQZ.isUnit).mpr (Setoid.refl _)
    exact WeierstrassCurve.Projective.Point.toAffine_of_equiv hRQ
  · -- P + O
    set x1 := P 0 / P 2; set y1 := P 1 / P 2
    have hy1 : y1 ≠ 0 := fun h => hno2 x1 (by linear_combination -hPcurve + h * y1)
    have hR : completeAdd5M a b P Q = (P 2 ^ 2 * Q 1 ^ 2 * y1) • ![x1, y1, 1] := by
      conv_lhs => rw [hPeq, hQeq]
      rw [completeAdd5M_smul_left, completeAdd5M_smul_right, smul_smul]
      have hbase : completeAdd5M a b ![x1, y1, 1] ![0, 1, 0] = y1 • ![x1, y1, 1] := by
        ext i; fin_cases i <;> (dsimp [completeAdd5M, crossBlock5M]; ring)
      rw [hbase, smul_smul]
    have hu : P 2 ^ 2 * Q 1 ^ 2 * y1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hPZ) (pow_ne_zero 2 hQY)) hy1
    have hP' : (shortW a b).Nonsingular ![x1, y1, 1] :=
      (WeierstrassCurve.Projective.nonsingular_smul _ hPZ.isUnit).mp (hPeq ▸ hP)
    have hRns : (shortW a b).Nonsingular (completeAdd5M a b P Q) := by
      rw [hR]; exact (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mpr hP'
    refine ⟨by rw [hR, smul_nz_iff hu]; exact Or.inr (Or.inr one_ne_zero), hRns, ?_⟩
    apply proj_point_eq_of_toAffine; rw [map_add]
    change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hRns) =
      WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP) + WeierstrassCurve.Projective.Point.toAffineLift (mkProj hQ)
    rw [proj_toAffine_mk_zero hQ hQZ, add_zero]
    have hRP : completeAdd5M a b P Q ≈ P := by
      conv_lhs => rw [hR]
      conv_rhs => rw [hPeq]
      exact (WeierstrassCurve.Projective.smul_equiv_smul _ _ hu.isUnit hPZ.isUnit).mpr (Setoid.refl _)
    exact WeierstrassCurve.Projective.Point.toAffine_of_equiv hRP
  · -- P + Q (both affine)
    set x1 := P 0 / P 2; set y1 := P 1 / P 2
    set x2 := Q 0 / Q 2; set y2 := Q 1 / Q 2
    have hP' : (shortW a b).Nonsingular ![x1, y1, 1] :=
      (WeierstrassCurve.Projective.nonsingular_smul _ hPZ.isUnit).mp (hPeq ▸ hP)
    have hQ' : (shortW a b).Nonsingular ![x2, y2, 1] :=
      (WeierstrassCurve.Projective.nonsingular_smul _ hQZ.isUnit).mp (hQeq ▸ hQ)
    have haff := completeAdd5M_affine_complete h2 h3 a b hno2 x1 y1 x2 y2 hP' hQ'
    have hR : completeAdd5M a b P Q = (P 2 ^ 2 * Q 2 ^ 2) • completeAdd5M a b ![x1, y1, 1] ![x2, y2, 1] := by
      conv_lhs => rw [hPeq, hQeq]
      rw [completeAdd5M_smul_left, completeAdd5M_smul_right, smul_smul]
    have hu : P 2 ^ 2 * Q 2 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hPZ) (pow_ne_zero 2 hQZ)
    rcases haff with ⟨hnz, hR', hmk'⟩
    have hRns : (shortW a b).NonsingularLift ⟦completeAdd5M a b P Q⟧ := by
      change (shortW a b).Nonsingular (completeAdd5M a b P Q)
      rw [hR]; exact (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mpr hR'
    refine ⟨by rw [hR, smul_nz_iff hu]; exact hnz, hRns, ?_⟩
    have hmk_eq : WeierstrassCurve.Projective.Point.mk hRns = WeierstrassCurve.Projective.Point.mk hR' := by
      apply WeierstrassCurve.Projective.Point.ext
      change ⟦completeAdd5M a b P Q⟧ = ⟦completeAdd5M a b ![x1, y1, 1] ![x2, y2, 1]⟧
      rw [hR]; exact WeierstrassCurve.Projective.smul_eq _ hu.isUnit
    have hP_eq : WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦P⟧ from hP) =
        WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦![x1, y1, 1]⟧ from hP') := by
      apply WeierstrassCurve.Projective.Point.ext
      change ⟦P⟧ = ⟦![x1, y1, 1]⟧
      conv_lhs => rw [hPeq]
      exact WeierstrassCurve.Projective.smul_eq _ hPZ.isUnit
    have hQ_eq : WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦Q⟧ from hQ) =
        WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦![x2, y2, 1]⟧ from hQ') := by
      apply WeierstrassCurve.Projective.Point.ext
      change ⟦Q⟧ = ⟦![x2, y2, 1]⟧
      conv_lhs => rw [hQeq]
      exact WeierstrassCurve.Projective.smul_eq _ hQZ.isUnit
    rw [hmk_eq, hP_eq, hQ_eq, hmk']

theorem cross_product_5m_block_and_complete_add_proof :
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
            WeierstrassCurve.Projective.Point.mk (show (shortW a b).NonsingularLift ⟦![x2, y2, 1]⟧ from hQ))) := by
  refine ⟨fun R _ A B C D E F => crossBlock5M_eq A B C D E F, ?_⟩
  intro K _ h2 h3 a b hno2
  refine ⟨shortW_disc_ne_zero_of_no2 h2 h3 hno2,
    fun P Q hP hQ => completeAdd5M_complete h2 h3 a b hno2 P Q hP hQ, ?_⟩
  intro P x2 y2 hP hQ
  simpa only [completeMixedAdd5M_eq] using completeAdd5M_complete h2 h3 a b hno2 P ![x2, y2, 1] hP hQ

/-! ## Theorem 2: Complete 3-Isogeny, Tripling, and Doubling on `j = 0` Curves -/

lemma psi3Iso_smul {R : Type*} [CommRing R] (b u : R) (P : Fin 3 → R) :
    psi3Iso b (u • P) = (u ^ 3) • psi3Iso b P := by
  ext i; fin_cases i <;> simp [psi3Iso] <;> ring

lemma iota3_smul {R : Type*} [CommRing R] (u : R) (P : Fin 3 → R) :
    iota3 (u • P) = u • iota3 P := by
  ext i; fin_cases i <;> simp [iota3] <;> ring

lemma completeTripleJ0_smul {R : Type*} [CommRing R] (b u : R) (P : Fin 3 → R) :
    completeTripleJ0 b (u • P) = (u ^ 9) • completeTripleJ0 b P := by
  simp only [completeTripleJ0, psi3Iso_smul, iota3_smul]; ring_nf

lemma completeDoubleJ0_smul {R : Type*} [CommRing R] (b u : R) (P : Fin 3 → R) :
    completeDoubleJ0 b (u • P) = (u ^ 4) • completeDoubleJ0 b P := by
  ext i; fin_cases i <;> simp [completeDoubleJ0] <;> ring

lemma psi3Iso_complete {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b : K) (hb : b ≠ 0)
    (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P) :
    let Q := psi3Iso b P
    (Q 0 ≠ 0 ∨ Q 1 ≠ 0 ∨ Q 2 ≠ 0) ∧ (shortW 0 (-27 * b)).Nonsingular Q := by
  have ⟨_, _, h8, _, h27, h729⟩ := ne_zero_of_mul_small h2 h3
  have hΔ' : 4 * (0 : K) ^ 3 + 27 * (-27 * b) ^ 2 ≠ 0 := by
    have : 4 * (0 : K) ^ 3 + 27 * (-27 * b) ^ 2 = 27 * 729 * b ^ 2 := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero h27 h729) (pow_ne_zero 2 hb)
  have heqP := (shortW_equation_iff 0 b P).mp hP.1
  have heqQ : (shortW 0 (-27 * b)).Equation (psi3Iso b P) := by
    rw [shortW_equation_iff]
    simp only [psi3Iso, fin3_val0, fin3_val1, fin3_val2, zero_mul, add_zero]
    linear_combination
      (P 1 ^ 6 + 9 * P 1 ^ 4 * P 2 ^ 2 * b + 27 * P 1 ^ 2 * P 2 ^ 4 * b ^ 2 + 27 * P 2 ^ 6 * b ^ 3) * heqP
  have hnzQ : (psi3Iso b P) 0 ≠ 0 ∨ (psi3Iso b P) 1 ≠ 0 ∨ (psi3Iso b P) 2 ≠ 0 := by
    rcases proj_decomp hP with ⟨hPZ, hPY, hPeq⟩ | ⟨hPZ, hPeq, _⟩
    · rw [hPeq, psi3Iso_smul, smul_nz_iff (pow_ne_zero 3 hPY)]
      right; left; simp [psi3Iso]
    · rw [hPeq, psi3Iso_smul, smul_nz_iff (pow_ne_zero 3 hPZ)]
      set y := P 1 / P 2
      by_cases hy2 : y ^ 2 = b
      · right; left
        have hy : y ≠ 0 := fun h => hb (by rw [← hy2, h]; ring)
        simp only [psi3Iso, fin3_val1, fin3_val2, one_pow, mul_one]
        have : y * (y ^ 2 - 9 * b) = -(8 * y * b) := by linear_combination y * hy2
        rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h8 hy) hb)
      · right; right
        simp only [psi3Iso, fin3_val1, fin3_val2, one_pow, mul_one, one_mul]
        exact sub_ne_zero.mpr hy2
  exact ⟨hnzQ, shortW_nonsingular_of_eq h2 h3 hΔ' heqQ hnzQ⟩

lemma completeDoubleJ0_complete {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b : K) (hb : b ≠ 0)
    (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P) :
    let D := completeDoubleJ0 b P
    (D 0 ≠ 0 ∨ D 1 ≠ 0 ∨ D 2 ≠ 0) ∧
    ∃ hD : (shortW 0 b).NonsingularLift ⟦D⟧,
      WeierstrassCurve.Projective.Point.mk hD =
        2 • WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP) := by
  classical
  have ⟨_, _, h8, _, h27, _⟩ := ne_zero_of_mul_small h2 h3
  have hΔ : 4 * (0 : K) ^ 3 + 27 * b ^ 2 ≠ 0 := by
    simpa using mul_ne_zero h27 (pow_ne_zero 2 hb)
  rcases proj_decomp hP with ⟨hPZ, hPY, hPeq⟩ | ⟨hPZ, hPeq, hPcurve⟩
  · -- P = O
    have hD : completeDoubleJ0 b P = (P 1 ^ 4) • ![0, 1, 0] := by
      conv_lhs => rw [hPeq]
      rw [completeDoubleJ0_smul]
      have h0 : completeDoubleJ0 b ![0, 1, 0] = ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [completeDoubleJ0]
      rw [h0]
    have hu : P 1 ^ 4 ≠ 0 := pow_ne_zero 4 hPY
    have hDns : (shortW 0 b).Nonsingular (completeDoubleJ0 b P) := by
      rw [hD]; exact (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mpr
        WeierstrassCurve.Projective.nonsingular_zero
    refine ⟨by rw [hD, smul_nz_iff hu]; exact Or.inr (Or.inl one_ne_zero), hDns, ?_⟩
    apply proj_point_eq_of_toAffine; rw [map_nsmul]
    change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hDns) =
      2 • WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP)
    rw [proj_toAffine_mk_zero hDns (by rw [hD]; simp), proj_toAffine_mk_zero hP hPZ, smul_zero]
  · -- P = P 2 • ![x, y, 1]
    set x := P 0 / P 2; set y := P 1 / P 2
    have hy2 : y ^ 2 = x ^ 3 + b := by linear_combination hPcurve
    have hP' : (shortW 0 b).Nonsingular ![x, y, 1] :=
      (WeierstrassCurve.Projective.nonsingular_smul _ hPZ.isUnit).mp (hPeq ▸ hP)
    have haP : (shortW 0 b).toAffine.Nonsingular x y :=
      (WeierstrassCurve.Projective.nonsingular_some x y).mp hP'
    have hD_smul : completeDoubleJ0 b P = (P 2 ^ 4) • completeDoubleJ0 b ![x, y, 1] := by
      conv_lhs => rw [hPeq]
      rw [completeDoubleJ0_smul]
    have hu : P 2 ^ 4 ≠ 0 := pow_ne_zero 4 hPZ
    by_cases hy : y = 0
    · -- 2-torsion point: y = 0, D = (0, -27 b^2, 0) ~ O = 2 • P
      have hD0 : completeDoubleJ0 b ![x, y, 1] = (-(27 * b ^ 2)) • ![0, 1, 0] := by
        ext i; fin_cases i <;> (dsimp [completeDoubleJ0]; rw [hy]; ring)
      have hv : -(27 * b ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h27 (pow_ne_zero 2 hb))
      have hDns : (shortW 0 b).Nonsingular (completeDoubleJ0 b P) := by
        rw [hD_smul, hD0, smul_smul]
        exact (WeierstrassCurve.Projective.nonsingular_smul _ (mul_ne_zero hu hv).isUnit).mpr
          WeierstrassCurve.Projective.nonsingular_zero
      refine ⟨by rw [hD_smul, hD0, smul_smul, smul_nz_iff (mul_ne_zero hu hv)]; exact Or.inr (Or.inl one_ne_zero), hDns, ?_⟩
      apply proj_point_eq_of_toAffine; rw [map_nsmul, two_nsmul]
      change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hDns) =
        WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP) + WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP)
      rw [proj_toAffine_mk_zero hDns (by rw [hD_smul, hD0]; simp), proj_toAffine_mk_some hP hPZ,
        WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortW_negY]; change y = -y; rw [hy, neg_zero])]
    · -- y ≠ 0: standard doubling
      have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
      have hZ_val : (completeDoubleJ0 b ![x, y, 1]) 2 = 8 * y ^ 3 := by
        simp [completeDoubleJ0, fin3_val2]
      have hZ_nz : (completeDoubleJ0 b ![x, y, 1]) 2 ≠ 0 := by
        rw [hZ_val]; exact mul_ne_zero h8 (pow_ne_zero 3 hy)
      have hxy : ¬(x = x ∧ y = (shortW 0 b).toAffine.negY x y) := by
        rw [shortW_negY]; rintro ⟨_, h⟩; exact h2y (by linear_combination h)
      have hns2 := WeierstrassCurve.Affine.nonsingular_add haP haP hxy
      set l := (shortW 0 b).toAffine.slope x x y y
      have hl : l = 3 * x ^ 2 / (2 * y) := by
        simp only [l]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [shortW_negY]; intro h; exact h2y (by linear_combination h))]
        simp only [shortW_negY]; ring
      have hX_val : (completeDoubleJ0 b ![x, y, 1]) 0 = (shortW 0 b).toAffine.addX x x l * (8 * y ^ 3) := by
        simp only [completeDoubleJ0, fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one, shortW_addX, hl]
        have hmul : ((3 * x ^ 2 / (2 * y)) ^ 2 - x - x) * (8 * y ^ 3) =
            2 * y * (9 * x ^ 4 - 8 * x * y ^ 2) := by field_simp [h2y]; ring
        rw [hmul]; linear_combination 18 * x * y * hy2
      have hY_val : (completeDoubleJ0 b ![x, y, 1]) 1 = (shortW 0 b).toAffine.addY x x y l * (8 * y ^ 3) := by
        simp only [completeDoubleJ0, fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one, shortW_addY, hl]
        have hmul : (3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - x - x)) - y) * (8 * y ^ 3) =
            3 * x ^ 2 * (12 * x * y ^ 2 - 9 * x ^ 4) - 8 * y ^ 4 := by field_simp [h2y]; ring
        rw [hmul]; linear_combination (27 * b - 27 * x ^ 3 + 9 * y ^ 2) * hy2
      have hDeq' : (shortW 0 b).Equation (completeDoubleJ0 b ![x, y, 1]) := by
        have heq_aff := (shortW_affine_equation_iff 0 b _ _).mp hns2.1
        rw [shortW_equation_iff, hZ_val, hX_val, hY_val]
        linear_combination (8 * y ^ 3) ^ 3 * heq_aff
      have hDns' : (shortW 0 b).Nonsingular (completeDoubleJ0 b ![x, y, 1]) :=
        shortW_nonsingular_of_eq h2 h3 hΔ hDeq' (Or.inr (Or.inr hZ_nz))
      have hDns : (shortW 0 b).Nonsingular (completeDoubleJ0 b P) := by
        rw [hD_smul]; exact (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mpr hDns'
      refine ⟨by rw [hD_smul, smul_nz_iff hu]; exact Or.inr (Or.inr hZ_nz), hDns, ?_⟩
      apply proj_point_eq_of_toAffine; rw [map_nsmul, two_nsmul]
      change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hDns) =
        WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP) + WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP)
      have hD_aff : WeierstrassCurve.Projective.Point.toAffineLift (mkProj hDns) =
          WeierstrassCurve.Projective.Point.toAffineLift (mkProj hDns') := by
        apply WeierstrassCurve.Projective.Point.toAffine_of_equiv
        rw [hD_smul]; exact WeierstrassCurve.Projective.smul_equiv _ hu.isUnit
      rw [hD_aff, proj_toAffine_mk_some hDns' hZ_nz, proj_toAffine_mk_some hP hPZ,
        WeierstrassCurve.Affine.Point.add_some hxy, affine_some_eq_iff, hZ_val]
      exact ⟨(div_eq_iff (mul_ne_zero h8 (pow_ne_zero 3 hy))).mpr hX_val,
        (div_eq_iff (mul_ne_zero h8 (pow_ne_zero 3 hy))).mpr hY_val⟩

lemma iota3_complete {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b : K) (hb : b ≠ 0)
    (P : Fin 3 → K) (hP : (shortW 0 (729 * b)).Nonsingular P) :
    let Q := iota3 P
    (Q 0 ≠ 0 ∨ Q 1 ≠ 0 ∨ Q 2 ≠ 0) ∧ (shortW 0 b).Nonsingular Q := by
  have ⟨_, _, _, _, h27, _⟩ := ne_zero_of_mul_small h2 h3
  have hΔ : 4 * (0 : K) ^ 3 + 27 * b ^ 2 ≠ 0 := by simpa using mul_ne_zero h27 (pow_ne_zero 2 hb)
  have heqP := (shortW_equation_iff 0 (729 * b) P).mp hP.1
  have heqQ : (shortW 0 b).Equation (iota3 P) := by
    rw [shortW_equation_iff]
    simp only [iota3, fin3_val0, fin3_val1, fin3_val2, zero_mul, add_zero]
    linear_combination 27 * heqP
  have hnzQ : (iota3 P) 0 ≠ 0 ∨ (iota3 P) 1 ≠ 0 ∨ (iota3 P) 2 ≠ 0 := by
    rcases shortW_nonsingular_nz hP with h | h | h
    · left; exact mul_ne_zero h3 h
    · right; left; exact h
    · right; right; exact mul_ne_zero h27 h
  exact ⟨hnzQ, shortW_nonsingular_of_eq h2 h3 hΔ heqQ hnzQ⟩

lemma completeTripleJ0_complete {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b : K) (hb : b ≠ 0)
    (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P) :
    let T := completeTripleJ0 b P
    (T 0 ≠ 0 ∨ T 1 ≠ 0 ∨ T 2 ≠ 0) ∧
    ∃ hT : (shortW 0 b).NonsingularLift ⟦T⟧,
      WeierstrassCurve.Projective.Point.mk hT =
        3 • WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP) := by
  classical
  have ⟨h4, h6, h8, _, h27, h729⟩ := ne_zero_of_mul_small h2 h3
  have h1 := psi3Iso_complete h2 h3 b hb P hP
  have hb' : -27 * b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h27) hb
  have h2_iso := psi3Iso_complete h2 h3 (-27 * b) hb' (psi3Iso b P) h1.2
  have h729_eq : -27 * (-27 * b) = 729 * b := by ring
  have h2_iso' : (shortW 0 (729 * b)).Nonsingular (psi3Iso (-27 * b) (psi3Iso b P)) := by
    rw [← h729_eq]; exact h2_iso.2
  have hT_ok := iota3_complete h2 h3 b hb _ h2_iso'
  refine ⟨hT_ok.1, hT_ok.2, ?_⟩
  apply proj_point_eq_of_toAffine; rw [map_nsmul]
  change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hT_ok.2) =
    3 • WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP)
  rcases proj_decomp hP with ⟨hPZ, hPY, hPeq⟩ | ⟨hPZ, hPeq, hPcurve⟩
  · -- P = O
    have hTZ : (completeTripleJ0 b P) 2 = 0 := by
      rw [hPeq, completeTripleJ0_smul]; simp [completeTripleJ0, psi3Iso, iota3]
    rw [proj_toAffine_mk_zero hT_ok.2 hTZ, proj_toAffine_mk_zero hP hPZ, smul_zero]
  · -- P = P 2 • ![x, y, 1]
    set x := P 0 / P 2; set y := P 1 / P 2
    have hy2 : y ^ 2 = x ^ 3 + b := by linear_combination hPcurve
    have hP' : (shortW 0 b).Nonsingular ![x, y, 1] :=
      (WeierstrassCurve.Projective.nonsingular_smul _ hPZ.isUnit).mp (hPeq ▸ hP)
    have haP : (shortW 0 b).toAffine.Nonsingular x y :=
      (WeierstrassCurve.Projective.nonsingular_some x y).mp hP'
    have hT_smul : completeTripleJ0 b P = (P 2 ^ 9) • completeTripleJ0 b ![x, y, 1] := by
      conv_lhs => rw [hPeq]
      rw [completeTripleJ0_smul]
    have hu : P 2 ^ 9 ≠ 0 := pow_ne_zero 9 hPZ
    have hT_aff : WeierstrassCurve.Projective.Point.toAffineLift (mkProj hT_ok.2) =
        WeierstrassCurve.Projective.Point.toAffine (shortW 0 b) (completeTripleJ0 b ![x, y, 1]) := by
      change WeierstrassCurve.Projective.Point.toAffine (shortW 0 b) (completeTripleJ0 b P) = _
      rw [hT_smul]; exact WeierstrassCurve.Projective.Point.toAffine_smul _ hu.isUnit
    have hTns' : (shortW 0 b).Nonsingular (completeTripleJ0 b ![x, y, 1]) :=
      (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mp (hT_smul ▸ hT_ok.2)
    rw [hT_aff, proj_toAffine_mk_some hP hPZ]
    change _ = 3 • WeierstrassCurve.Affine.Point.some x y haP
    clear_value x y
    by_cases hy : y = 0
    · -- 2-torsion: 3 • P = P
      have hT0 : completeTripleJ0 b ![x, y, 1] = (-(729 * b ^ 4)) • ![x, y, 1] := by
        ext i; fin_cases i <;> simp [completeTripleJ0, psi3Iso, iota3, hy] <;> ring
      have hv : -(729 * b ^ 4) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h729 (pow_ne_zero 4 hb))
      rw [hT0, WeierstrassCurve.Projective.Point.toAffine_smul _ hv.isUnit,
        WeierstrassCurve.Projective.Point.toAffine_some hP']
      have h2P0 : (WeierstrassCurve.Affine.Point.some x y haP) +
          (WeierstrassCurve.Affine.Point.some x y haP) = 0 :=
        WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortW_negY, hy, neg_zero])
      rw [show (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y haP =
        (WeierstrassCurve.Affine.Point.some x y haP + WeierstrassCurve.Affine.Point.some x y haP) +
        WeierstrassCurve.Affine.Point.some x y haP by rw [succ_nsmul, two_nsmul], h2P0, zero_add]
    · -- y ≠ 0: first simplify psi3Iso b ![x, y, 1] using hy2
      have hpsi1 : psi3Iso b ![x, y, 1] = ![x * (x ^ 3 + 4 * b), y * (x ^ 3 - 8 * b), x ^ 3] := by
        ext i; fin_cases i
        · change psi3Iso b ![x, y, 1] 0 = ![x * (x ^ 3 + 4 * b), y * (x ^ 3 - 8 * b), x ^ 3] 0
          simp only [psi3Iso, fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one, hy2]; ring
        · change psi3Iso b ![x, y, 1] 1 = ![x * (x ^ 3 + 4 * b), y * (x ^ 3 - 8 * b), x ^ 3] 1
          simp only [psi3Iso, fin3_val1, fin3_val2, one_pow, mul_one, hy2]; ring
        · change psi3Iso b ![x, y, 1] 2 = ![x * (x ^ 3 + 4 * b), y * (x ^ 3 - 8 * b), x ^ 3] 2
          simp only [psi3Iso, fin3_val1, fin3_val2, one_pow, mul_one, one_mul, hy2]; ring
      have hT_simp : completeTripleJ0 b ![x, y, 1] =
          ![768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13,
            y * (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12),
            27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3] := by
        simp only [completeTripleJ0, hpsi1]
        have hy2sq : (y * (x ^ 3 - 8 * b)) ^ 2 = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by
          calc (y * (x ^ 3 - 8 * b)) ^ 2 = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 := by ring
            _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by rw [hy2]
        ext i; fin_cases i
        · change iota3 (psi3Iso (-27 * b) ![x * (x ^ 3 + 4 * b), y * (x ^ 3 - 8 * b), x ^ 3]) 0 =
            ![768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13,
              y * (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12),
              27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3] 0
          simp only [iota3, psi3Iso, fin3_val0, fin3_val1, fin3_val2, hy2sq]; ring
        · change iota3 (psi3Iso (-27 * b) ![x * (x ^ 3 + 4 * b), y * (x ^ 3 - 8 * b), x ^ 3]) 1 =
            ![768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13,
              y * (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12),
              27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3] 1
          simp only [iota3, psi3Iso, fin3_val1, fin3_val2, hy2sq]; ring
        · change iota3 (psi3Iso (-27 * b) ![x * (x ^ 3 + 4 * b), y * (x ^ 3 - 8 * b), x ^ 3]) 2 =
            ![768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13,
              y * (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12),
              27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3] 2
          simp only [iota3, psi3Iso, fin3_val1, fin3_val2, hy2sq]; ring
      have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
      have hxy1 : ¬(x = x ∧ y = (shortW 0 b).toAffine.negY x y) := by
        rw [shortW_negY]; rintro ⟨_, h⟩; exact h2y (by linear_combination h)
      have hns2 := WeierstrassCurve.Affine.nonsingular_add haP haP hxy1
      set l2 := (shortW 0 b).toAffine.slope x x y y
      have hl2 : l2 = 3 * x ^ 2 / (2 * y) := by
        simp only [l2]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [shortW_negY]; intro h; exact h2y (by linear_combination h))]
        simp only [shortW_negY]; ring
      set x2 := (shortW 0 b).toAffine.addX x x l2
      set y2 := (shortW 0 b).toAffine.addY x x y l2
      have hx2_eq : x2 = x * (x ^ 3 - 8 * b) / (4 * y ^ 2) := by
        simp only [x2, shortW_addX, hl2]
        have hstep : (3 * x ^ 2 / (2 * y)) ^ 2 - x - x = (9 * x ^ 4 - 8 * x * y ^ 2) / (4 * y ^ 2) := by
          field_simp [h2y]; ring
        rw [hstep]; congr 1; linear_combination -8 * x * hy2
      have hy2_eq : y2 = (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3) := by
        simp only [y2, shortW_addY, hl2]
        have hstep : 3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - x - x)) - y =
            (36 * x ^ 3 * y ^ 2 - 27 * x ^ 6 - 8 * y ^ 4) / (8 * y ^ 3) := by
          field_simp [h2y]; ring
        rw [hstep]; congr 1
        rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]; ring
      have hdx2 : x2 - x = -(3 * x * (x ^ 3 + 4 * b)) / (4 * y ^ 2) := by
        rw [hx2_eq]; field_simp [h4, hy]; rw [hy2]; ring
      have h3P_eq : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y haP =
          WeierstrassCurve.Affine.Point.some x2 y2 hns2 + WeierstrassCurve.Affine.Point.some x y haP := by
        rw [succ_nsmul, two_nsmul, WeierstrassCurve.Affine.Point.add_some hxy1]
      rw [h3P_eq]
      by_cases h3tor : x * (x ^ 3 + 4 * b) = 0
      · -- 3-torsion: x = 0 or x^3 + 4*b = 0 => x2 = x, y2 = -y => 3 • P = 0, and T 2 = 0
        have hTZ : (completeTripleJ0 b ![x, y, 1]) 2 = 0 := by
          rw [hT_simp]; simp only [fin3_val2]
          have : 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 = 27 * (x * (x ^ 3 + 4 * b)) ^ 3 := by ring
          rw [this, h3tor]; ring
        have hx2x : x2 = x := by
          have : x2 - x = 0 := by rw [hdx2, mul_assoc, h3tor]; simp
          linear_combination this
        have hy2y : y2 = (shortW 0 b).toAffine.negY x y := by
          rw [shortW_negY, hy2_eq]; field_simp [h8, hy]
          rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]
          rcases mul_eq_zero.mp h3tor with hx0 | h4b
          · rw [hx0]; ring
          · linear_combination 9 * x ^ 3 * h4b
        rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero hTZ,
          WeierstrassCurve.Affine.Point.add_of_Y_eq hx2x hy2y]
      · -- Generic case: x * (x^3 + 4*b) ≠ 0 => x2 ≠ x, T 2 ≠ 0
        have hTZ_nz : (completeTripleJ0 b ![x, y, 1]) 2 ≠ 0 := by
          rw [hT_simp]; simp only [fin3_val2]
          have : 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 = 27 * (x * (x ^ 3 + 4 * b)) ^ 3 := by ring
          rw [this]; exact mul_ne_zero h27 (pow_ne_zero 3 h3tor)
        have hx2_ne : x2 ≠ x := by
          intro h; apply h3tor
          have h0 : -(3 * x * (x ^ 3 + 4 * b)) / (4 * y ^ 2) = 0 := by rw [← hdx2, h, sub_self]
          have h1' : -(3 * x * (x ^ 3 + 4 * b)) = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero h4 (pow_ne_zero 2 hy))
          have h2' : 3 * (x * (x ^ 3 + 4 * b)) = 0 := by linear_combination -h1'
          exact (mul_eq_zero.mp h2').resolve_left h3
        have hxy2 : ¬(x2 = x ∧ y2 = (shortW 0 b).toAffine.negY x y) := fun h => hx2_ne h.1
        rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hTns' hTZ_nz,
          WeierstrassCurve.Affine.Point.add_some hxy2, affine_some_eq_iff]
        set l3 := (shortW 0 b).toAffine.slope x2 x y2 y
        have hdy2 : y2 - y = (-7 * x ^ 6 + 4 * b * x ^ 3 - 16 * b ^ 2) / (8 * y ^ 3) := by
          rw [hy2_eq]; field_simp [h8, hy]
          rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]; ring
        have hl3 : l3 = (-7 * x ^ 6 + 4 * b * x ^ 3 - 16 * b ^ 2) / (-(6 * x * y * (x ^ 3 + 4 * b))) := by
          simp only [l3, WeierstrassCurve.Affine.slope_of_X_ne hx2_ne, hdy2, hdx2]
          have hd1 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
          have hd2 : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hy)
          have hd3 : -(3 * x * (x ^ 3 + 4 * b)) ≠ 0 := neg_ne_zero.mpr (by rw [mul_assoc]; exact mul_ne_zero h3 h3tor)
          have hd4 : -(6 * x * y * (x ^ 3 + 4 * b)) ≠ 0 :=
            neg_ne_zero.mpr (by
              have : 6 * x * y * (x ^ 3 + 4 * b) = 6 * y * (x * (x ^ 3 + 4 * b)) := by ring
              rw [this]; exact mul_ne_zero (mul_ne_zero h6 hy) h3tor)
          field_simp [hd1, hd2, hd3, hd4]; ring
        have hden3 : -(6 * x * y * (x ^ 3 + 4 * b)) ≠ 0 :=
          neg_ne_zero.mpr (by
            have : 6 * x * y * (x ^ 3 + 4 * b) = 6 * y * (x * (x ^ 3 + 4 * b)) := by ring
            rw [this]; exact mul_ne_zero (mul_ne_zero h6 hy) h3tor)
        have hx_nz : x ≠ 0 := left_ne_zero_of_mul h3tor
        have h4b_nz : x ^ 3 + 4 * b ≠ 0 := right_ne_zero_of_mul h3tor
        have hden3_pos : 6 * x * y * (x ^ 3 + 4 * b) ≠ 0 := by
          have : 6 * x * y * (x ^ 3 + 4 * b) = 6 * y * (x * (x ^ 3 + 4 * b)) := by ring
          rw [this]; exact mul_ne_zero (mul_ne_zero h6 hy) h3tor
        have hl3_clean : l3 = (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) := by
          rw [hl3, div_neg, ← neg_div]; congr 1; ring
        have hDsq : (6 * x * y * (x ^ 3 + 4 * b)) ^ 2 = 36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2 := by
          calc (6 * x * y * (x ^ 3 + 4 * b)) ^ 2 = 36 * x ^ 2 * y ^ 2 * (x ^ 3 + 4 * b) ^ 2 := by ring
            _ = 36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2 := by rw [hy2]
        have hx2_clean : x2 = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) := by rw [hx2_eq, hy2]
        have hxb_nz : x ^ 3 + b ≠ 0 := by rw [← hy2]; exact pow_ne_zero 2 hy
        have hx3_val : (shortW 0 b).toAffine.addX x2 x l3 * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) =
            768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13 := by
          rw [shortW_addX, hl3_clean, hx2_clean, div_pow, hDsq]
          have hdenA : 36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2 ≠ 0 := by
            rw [← hDsq]; exact pow_ne_zero 2 hden3_pos
          have hdenB : 4 * (x ^ 3 + b) ≠ 0 := mul_ne_zero h4 hxb_nz
          apply mul_left_cancel₀ hdenA
          have h1 : 36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2 *
              (((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) ^ 2 / (36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2) -
                x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) - x) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) =
              ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) ^ 2 -
                9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 * (x * (x ^ 3 - 8 * b)) -
                36 * x ^ 3 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) := by
            have ht1 : 36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2 *
                ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) ^ 2 / (36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2)) =
                (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) ^ 2 := mul_div_cancel₀ _ hdenA
            have ht2 : 36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2 *
                (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))) =
                9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 * (x * (x ^ 3 - 8 * b)) := by
              have hfac : 36 * x ^ 2 * (x ^ 3 + b) * (x ^ 3 + 4 * b) ^ 2 =
                  9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 * (4 * (x ^ 3 + b)) := by ring
              rw [hfac, mul_assoc, mul_div_cancel₀ _ hdenB]
            rw [← mul_assoc, mul_sub, mul_sub, ht1, ht2]; ring
          rw [h1]; ring
        constructor
        · rw [div_eq_iff hTZ_nz, hT_simp]
          simp only [fin3_val0, fin3_val2]; exact hx3_val.symm
        · rw [div_eq_iff hTZ_nz, hT_simp]
          simp only [fin3_val1, fin3_val2]
          have hx3_div : (shortW 0 b).toAffine.addX x2 x l3 =
              (768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
              (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) :=
            (eq_div_iff (by
              have : 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 = 27 * (x * (x ^ 3 + 4 * b)) ^ 3 := by ring
              rw [this]; exact mul_ne_zero h27 (pow_ne_zero 3 h3tor))).mpr hx3_val
          have hTZ_nz' : 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 ≠ 0 := by
            have : 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 = 27 * (x * (x ^ 3 + 4 * b)) ^ 3 := by ring
            rw [this]; exact mul_ne_zero h27 (pow_ne_zero 3 h3tor)
          have hy3_eq : (shortW 0 b).toAffine.addY x2 x y2 l3 =
              l3 * (x2 - (shortW 0 b).toAffine.addX x2 x l3) - y2 := by
            rw [shortW_addY, shortW_addX]
          rw [hy3_eq, hx3_div, hl3_clean, hx2_clean, hy2_eq]
          have hden1 : 6 * x * y * (x ^ 3 + 4 * b) ≠ 0 := hden3_pos
          have hden2 : 4 * (x ^ 3 + b) ≠ 0 := mul_ne_zero h4 hxb_nz
          have hden3' : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hy)
          have hmul_den : 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) ≠ 0 := mul_ne_zero hden3' hden1
          apply mul_left_cancel₀ hmul_den
          have hlhs : 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
              (y * (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12)) =
              48 * x * (x ^ 3 + 4 * b) * (x ^ 3 + b) ^ 2 * y *
                (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12) := by
            calc 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                (y * (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12))
                = 48 * x * (x ^ 3 + 4 * b) * (y ^ 2) ^ 2 * y *
                    (-512 * b ^ 4 - 320 * b ^ 3 * x ^ 3 - 1776 * b ^ 2 * x ^ 6 + 220 * b * x ^ 9 + x ^ 12) := by ring
              _ = _ := by rw [hy2]
          have hrhs : 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
              (((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) -
                  (768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
                    (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) -
                (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3)) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) =
              (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) *
                (2 * y * (x * (x ^ 3 - 8 * b)) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) -
                  8 * (x ^ 3 + b) * y * (768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13)) -
              (6 * x * y * (x ^ 3 + 4 * b)) * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) := by
            have hy3_eq' : 8 * y ^ 3 = 2 * y * (4 * (x ^ 3 + b)) := by
              calc 8 * y ^ 3 = 2 * y * (4 * y ^ 2) := by ring
                _ = 2 * y * (4 * (x ^ 3 + b)) := by rw [hy2]
            have hA : 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                  (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)))) =
                (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) * (2 * y * (x * (x ^ 3 - 8 * b))) := by
              have h1 : (6 * x * y * (x ^ 3 + 4 * b)) *
                  ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b))) =
                  7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2 := mul_div_cancel₀ _ hden1
              have h2' : 8 * y ^ 3 * (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))) =
                  2 * y * (x * (x ^ 3 - 8 * b)) := by
                rw [hy3_eq', mul_assoc, mul_div_cancel₀ _ hden2]
              calc 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                    ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                      (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))))
                  = ((6 * x * y * (x ^ 3 + 4 * b)) *
                      ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)))) *
                    (8 * y ^ 3 * (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)))) := by ring
                _ = (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) * (2 * y * (x * (x ^ 3 - 8 * b))) := by rw [h1, h2']
            have hB : 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                  ((768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
                    (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3))) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) =
                (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) *
                  (8 * (x ^ 3 + b) * y * (768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13)) := by
              have h1 : (6 * x * y * (x ^ 3 + 4 * b)) *
                  ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b))) =
                  7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2 := mul_div_cancel₀ _ hden1
              have h2' : ((768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
                    (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) =
                  768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13 := div_mul_cancel₀ _ hTZ_nz'
              have h3' : 8 * y ^ 3 = 8 * (x ^ 3 + b) * y := by rw [hy3_eq']; ring
              calc 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                    ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                      ((768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
                        (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3))) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)
                  = ((6 * x * y * (x ^ 3 + 4 * b)) *
                      ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)))) *
                    (8 * y ^ 3 *
                      (((768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
                        (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3))) := by ring
                _ = _ := by rw [h1, h2', h3']
            have hC : 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                ((x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3)) =
                (6 * x * y * (x ^ 3 + 4 * b)) * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) := by
              have h1 : 8 * y ^ 3 * ((x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3)) =
                  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := mul_div_cancel₀ _ hden3'
              calc 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) * ((x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3))
                  = (6 * x * y * (x ^ 3 + 4 * b)) * (8 * y ^ 3 * ((x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3))) := by ring
                _ = _ := by rw [h1]
            have hstep : 8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                (((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                  (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) -
                    (768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
                      (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) -
                  (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3)) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) =
                (8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                  ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                    (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))))) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) -
                (8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                  ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
                    ((768 * b ^ 4 * x + 768 * b ^ 3 * x ^ 4 - 1008 * b ^ 2 * x ^ 7 - 276 * b * x ^ 10 + 3 * x ^ 13) /
                      (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3))) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)) -
                (8 * y ^ 3 * (6 * x * y * (x ^ 3 + 4 * b)) *
                  ((x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3))) * (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) := by ring
            rw [hstep, hA, hB, hC]; ring
          rw [hlhs, hrhs]; ring

theorem complete_3isogeny_tripling_and_doubling_j0_proof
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
          2 • WeierstrassCurve.Projective.Point.mk (show (shortW 0 b).NonsingularLift ⟦P⟧ from hP)) := by
  classical
  have ⟨_, _, _, _, h27, _⟩ := ne_zero_of_mul_small h2 h3
  have hΔ : 4 * (0 : K) ^ 3 + 27 * b ^ 2 ≠ 0 := by simpa using mul_ne_zero h27 (pow_ne_zero 2 hb)
  refine ⟨fun P hP => psi3Iso_complete h2 h3 b hb P hP, ?_, ?_,
    fun P hP => completeTripleJ0_complete h2 h3 b hb P hP,
    fun P hP => completeDoubleJ0_complete h2 h3 b hb P hP⟩
  · ext i; fin_cases i <;> simp [psi3Iso]
  · intro y hy
    have hP : (shortW 0 b).Nonsingular ![0, y, 1] :=
      shortW_nonsingular_of_eq h2 h3 hΔ
        ((shortW_equation_iff 0 b ![0, y, 1]).mpr (by simp [hy])) (Or.inr (Or.inr one_ne_zero))
    have hQ := (psi3Iso_complete h2 h3 b hb ![0, y, 1] hP).2
    refine ⟨hQ, ?_⟩
    apply proj_point_eq_of_toAffine
    change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hQ) =
      WeierstrassCurve.Projective.Point.toAffineLift 0
    rw [WeierstrassCurve.Projective.Point.toAffineLift_zero,
      proj_toAffine_mk_zero hQ (by simp [psi3Iso, hy])]

/-! ## Theorem 3: Complete `ω`, `τ = θ ∘ ψ_b = 1 - ω`, and Horner Base-3 Algorithm 1 -/

lemma omegaMap_smul {R : Type*} [CommRing R] (β u : R) (P : Fin 3 → R) :
    omegaMap β (u • P) = u • omegaMap β P := by
  ext i; fin_cases i <;> simp [omegaMap]; ring

lemma thetaIso_smul {R : Type*} [CommRing R] (β u : R) (P : Fin 3 → R) :
    thetaIso β (u • P) = u • thetaIso β P := by
  ext i; fin_cases i <;> simp [thetaIso] <;> ring

lemma tauMap_smul {R : Type*} [CommRing R] (b β u : R) (P : Fin 3 → R) :
    tauMap b β (u • P) = (u ^ 3) • tauMap b β P := by
  simp only [tauMap, psi3Iso_smul, thetaIso_smul]

lemma beta_props {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {β : K} (hβ : β ^ 2 + β + 1 = 0) :
    β ^ 3 = 1 ∧ β ≠ 0 ∧ β ≠ 1 ∧ 1 - β ≠ 0 ∧ (1 - β) ^ 2 = -3 * β ∧ (1 - β) ^ 6 = -27 := by
  have hβ3 : β ^ 3 = 1 := by linear_combination (β - 1) * hβ
  have hβ0 : β ≠ 0 := fun h => by rw [h] at hβ; norm_num at hβ
  have hβ1 : β ≠ 1 := fun h => h3 (by rw [h] at hβ; linear_combination hβ)
  have h1mβ : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have hsq : (1 - β) ^ 2 = -3 * β := by linear_combination hβ
  have h6 : (1 - β) ^ 6 = -27 := by
    calc (1 - β) ^ 6 = ((1 - β) ^ 2) ^ 3 := by ring
      _ = (-3 * β) ^ 3 := by rw [hsq]
      _ = -27 * β ^ 3 := by ring
      _ = -27 := by rw [hβ3]; ring
  exact ⟨hβ3, hβ0, hβ1, h1mβ, hsq, h6⟩

lemma omegaMap_complete {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0)
    (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P) :
    let W := omegaMap β P
    (W 0 ≠ 0 ∨ W 1 ≠ 0 ∨ W 2 ≠ 0) ∧ (shortW 0 b).Nonsingular W := by
  have ⟨_, _, _, _, h27, _⟩ := ne_zero_of_mul_small h2 h3
  have ⟨hβ3, hβ0, _, _, _, _⟩ := beta_props h3 hβ
  have hΔ : 4 * (0 : K) ^ 3 + 27 * b ^ 2 ≠ 0 := by simpa using mul_ne_zero h27 (pow_ne_zero 2 hb)
  have heqP := (shortW_equation_iff 0 b P).mp hP.1
  have heqW : (shortW 0 b).Equation (omegaMap β P) := by
    rw [shortW_equation_iff]
    simp only [omegaMap, fin3_val0, fin3_val1, fin3_val2, zero_mul, add_zero]
    linear_combination heqP - P 0 ^ 3 * hβ3
  have hnzW : (omegaMap β P) 0 ≠ 0 ∨ (omegaMap β P) 1 ≠ 0 ∨ (omegaMap β P) 2 ≠ 0 := by
    rcases shortW_nonsingular_nz hP with h | h | h
    · left; exact mul_ne_zero hβ0 h
    · right; left; exact h
    · right; right; exact h
  exact ⟨hnzW, shortW_nonsingular_of_eq h2 h3 hΔ heqW hnzW⟩

lemma thetaIso_complete {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0)
    (P : Fin 3 → K) (hP : (shortW 0 (-27 * b)).Nonsingular P) :
    let Q := thetaIso β P
    (Q 0 ≠ 0 ∨ Q 1 ≠ 0 ∨ Q 2 ≠ 0) ∧ (shortW 0 b).Nonsingular Q := by
  have ⟨_, _, _, _, h27, _⟩ := ne_zero_of_mul_small h2 h3
  have ⟨_, _, _, h1mβ, _, h6⟩ := beta_props h3 hβ
  have hΔ : 4 * (0 : K) ^ 3 + 27 * b ^ 2 ≠ 0 := by simpa using mul_ne_zero h27 (pow_ne_zero 2 hb)
  have heqP := (shortW_equation_iff 0 (-27 * b) P).mp hP.1
  have heqQ : (shortW 0 b).Equation (thetaIso β P) := by
    rw [shortW_equation_iff]
    simp only [thetaIso, fin3_val0, fin3_val1, fin3_val2, zero_mul, add_zero]
    linear_combination (1 - β) ^ 3 * heqP - b * P 2 ^ 3 * (1 - β) ^ 3 * h6
  have hnzQ : (thetaIso β P) 0 ≠ 0 ∨ (thetaIso β P) 1 ≠ 0 ∨ (thetaIso β P) 2 ≠ 0 := by
    rcases shortW_nonsingular_nz hP with h | h | h
    · left; exact mul_ne_zero h1mβ h
    · right; left; exact h
    · right; right; exact mul_ne_zero (pow_ne_zero 3 h1mβ) h
  exact ⟨hnzQ, shortW_nonsingular_of_eq h2 h3 hΔ heqQ hnzQ⟩

lemma tauMap_complete {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0)
    (P : Fin 3 → K) (hP : (shortW 0 b).Nonsingular P) :
    let T := tauMap b β P
    (T 0 ≠ 0 ∨ T 1 ≠ 0 ∨ T 2 ≠ 0) ∧ (shortW 0 b).Nonsingular T :=
  thetaIso_complete h2 h3 b β hb hβ (psi3Iso b P) (psi3Iso_complete h2 h3 b hb P hP).2

/-- Affine `ω` endomorphism on `(shortW 0 b).toAffine.Point`. -/
private def omegaAff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0) :
    (shortW 0 b).toAffine.Point → (shortW 0 b).toAffine.Point
  | 0 => 0
  | .some x y h => .some (β * x) y <| by
      have hP : (shortW 0 b).Nonsingular ![x, y, 1] :=
        (WeierstrassCurve.Projective.nonsingular_some x y).mpr h
      have hW := (omegaMap_complete h2 h3 b β hb hβ ![x, y, 1] hP).2
      exact (WeierstrassCurve.Projective.nonsingular_some (β * x) y).mp hW

private lemma omegaAff_add {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0)
    (P Q : (shortW 0 b).toAffine.Point) :
    omegaAff h2 h3 b β hb hβ (P + Q) = omegaAff h2 h3 b β hb hβ P + omegaAff h2 h3 b β hb hβ Q := by
  have ⟨hβ3, hβ0, _, _, _, _⟩ := beta_props h3 hβ
  rcases P with _ | ⟨x1, y1, h1⟩ <;> rcases Q with _ | ⟨x2, y2, h2p⟩
  · rfl
  · rfl
  · rfl
  · simp only [omegaAff]
    by_cases hxy : x1 = x2 ∧ y1 = (shortW 0 b).toAffine.negY x2 y2
    · have hxy' : β * x1 = β * x2 ∧ y1 = (shortW 0 b).toAffine.negY (β * x2) y2 := by
        rw [shortW_negY] at hxy ⊢; exact ⟨congrArg (β * ·) hxy.1, hxy.2⟩
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
    · have hxy' : ¬(β * x1 = β * x2 ∧ y1 = (shortW 0 b).toAffine.negY (β * x2) y2) := by
        rw [shortW_negY] at hxy ⊢
        rintro ⟨hx, hy⟩; exact hxy ⟨mul_left_cancel₀ hβ0 hx, hy⟩
      rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hxy']
      simp only [affine_some_eq_iff, shortW_addX, shortW_addY]
      by_cases hx : x1 = x2
      · subst hx
        have hyn : y1 ≠ (shortW 0 b).toAffine.negY x1 y2 := fun h => hxy ⟨rfl, h⟩
        have hyn' : y1 ≠ (shortW 0 b).toAffine.negY (β * x1) y2 := by
          rw [shortW_negY] at hyn ⊢; exact hyn
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyn,
          WeierstrassCurve.Affine.slope_of_Y_ne rfl hyn']
        simp only [shortW_negY]
        have h2y : 2 * y1 ≠ 0 := by
          intro h; apply hyn
          have hy12 : y1 = y2 ∨ y1 = -y2 := by
            have e1 := (shortW_affine_equation_iff 0 b x1 y1).mp h1.1
            have e2 := (shortW_affine_equation_iff 0 b x1 y2).mp h2p.1
            have : (y1 - y2) * (y1 + y2) = 0 := by linear_combination e1 - e2
            rcases mul_eq_zero.mp this with h' | h'
            · left; linear_combination h'
            · right; linear_combination h'
          rcases hy12 with rfl | rfl
          · rw [shortW_negY]; linear_combination h
          · rw [shortW_negY]
        have h2y_eq : y1 - -y1 = 2 * y1 := by ring
        have hy1 : y1 ≠ 0 := right_ne_zero_of_mul h2y
        rw [h2y_eq]
        constructor
        · field_simp [h2, hy1]; ring_nf
          rw [show β ^ 4 = β ^ 3 * β by ring, hβ3]; ring
        · field_simp [h2, hy1]; ring_nf
          rw [show β ^ 6 = (β ^ 3) ^ 2 by ring, hβ3]; ring
      · have hbx : β * x1 ≠ β * x2 := fun h => hx (mul_left_cancel₀ hβ0 h)
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hbx]
        have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
        have hbdx : β * x1 - β * x2 = β * (x1 - x2) := by ring
        rw [hbdx]
        constructor
        · field_simp [hβ0, hdx]; rw [hβ3]; ring
        · field_simp [hβ0, hdx]; rw [hβ3]; ring

private lemma omegaAff_cube {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0)
    (P : (shortW 0 b).toAffine.Point) :
    omegaAff h2 h3 b β hb hβ (omegaAff h2 h3 b β hb hβ (omegaAff h2 h3 b β hb hβ P)) = P := by
  have ⟨hβ3, _, _, _, _, _⟩ := beta_props h3 hβ
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp [omegaAff]; linear_combination x * hβ3

private lemma omegaAff_sum_zero {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (b β : K) (hb : b ≠ 0) (hβ : β ^ 2 + β + 1 = 0)
    (P : (shortW 0 b).toAffine.Point) :
    P + omegaAff h2 h3 b β hb hβ P + omegaAff h2 h3 b β hb hβ (omegaAff h2 h3 b β hb hβ P) = 0 := by
  have ⟨_, _, _, h1mβ, _, _⟩ := beta_props h3 hβ
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [omegaAff]
    by_cases hx : x = 0
    · subst hx
      have heq := (shortW_affine_equation_iff 0 b 0 y).mp h.1
      have hy0 : y ≠ 0 := fun h0 => hb (by linear_combination -heq + h0 * y)
      have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy0
      have hxy : ¬((0 : K) = β * 0 ∧ y = (shortW 0 b).toAffine.negY (β * 0) y) := by
        rw [shortW_negY]; rintro ⟨_, hy'⟩; exact h2y (by linear_combination hy')
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      have hl : (shortW 0 b).toAffine.slope 0 (β * 0) y y = 0 := by
        rw [mul_zero, WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [shortW_negY]; intro hy'; exact h2y (by linear_combination hy'))]
        simp
      have hx3 : (shortW 0 b).toAffine.addX 0 (β * 0) ((shortW 0 b).toAffine.slope 0 (β * 0) y y) = β * (β * 0) := by
        rw [hl, shortW_addX]; ring
      have hy3 : (shortW 0 b).toAffine.addY 0 (β * 0) y ((shortW 0 b).toAffine.slope 0 (β * 0) y y) =
          (shortW 0 b).toAffine.negY (β * (β * 0)) y := by
        rw [hl, shortW_addY, shortW_negY]; ring
      exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx3 hy3
    · have hne : x ≠ β * x := fun h' => h1mβ (by
        have : (1 - β) * x = 0 := by linear_combination h'
        exact (mul_eq_zero.mp this).resolve_right hx)
      have hxy : ¬(x = β * x ∧ y = (shortW 0 b).toAffine.negY (β * x) y) := fun h' => hne h'.1
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      have hl : (shortW 0 b).toAffine.slope x (β * x) y y = 0 := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hne]; simp
      have hx3 : (shortW 0 b).toAffine.addX x (β * x) ((shortW 0 b).toAffine.slope x (β * x) y y) = β * (β * x) := by
        rw [hl, shortW_addX]; linear_combination -x * hβ
      have hy3 : (shortW 0 b).toAffine.addY x (β * x) y ((shortW 0 b).toAffine.slope x (β * x) y y) =
          (shortW 0 b).toAffine.negY (β * (β * x)) y := by
        rw [hl, shortW_addY, shortW_negY]; ring
      exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx3 hy3

/-- Helper: `eisenAct τ` respects `eisenMul` when `τ` is an additive endomorphism with `τ² = 3τ - 3`. -/
private lemma eisenAct_mul {G : Type*} [AddCommGroup G] (τ : G → G)
    (hadd : ∀ P Q, τ (P + Q) = τ P + τ Q) (hsq : ∀ P, τ (τ P) = 3 • τ P - 3 • P)
    (α γ : ℤ × ℤ) (P : G) :
    eisenAct τ (eisenMul α γ) P = eisenAct τ α (eisenAct τ γ P) := by
  let f : G →+ G := ⟨⟨τ, by
    have := hadd 0 0; rw [add_zero] at this
    exact add_right_cancel (by rw [zero_add]; exact this.symm)⟩, hadd⟩
  have hτ : ∀ Q, τ Q = f Q := fun _ => rfl
  simp only [eisenAct, eisenMul, hτ]
  rw [zsmul_add, map_add, map_zsmul, map_zsmul, ← hτ, ← hτ, hsq, zsmul_add, zsmul_sub]
  have h3a : (3 : ℕ) • τ P = (3 : ℤ) • τ P := by rw [← natCast_zsmul]; rfl
  have h3b : (3 : ℕ) • P = (3 : ℤ) • P := by rw [← natCast_zsmul]; rfl
  rw [h3a, h3b, zsmul_sub]
  simp only [smul_smul, sub_zsmul, add_zsmul, hτ]
  have e1 : α.2 * (γ.2 * 3) = 3 * α.2 * γ.2 := by ring
  rw [e1]; abel

private lemma hornerTauEval_eq_sum {G : Type*} [AddCommGroup G] (τ : G → G)
    (hadd : ∀ P Q, τ (P + Q) = τ P + τ Q) (hsq : ∀ P, τ (τ P) = 3 • τ P - 3 • P)
    (d : ℕ → ℤ × ℤ) (ℓ : ℕ) (P : G) :
    hornerTauEval τ d ℓ P = ∑ i ∈ Finset.range ℓ, (τ^[i]) (eisenAct τ (d i) P) := by
  let f : G →+ G := ⟨⟨τ, by
    have := hadd 0 0; rw [add_zero] at this
    exact add_right_cancel (by rw [zero_add]; exact this.symm)⟩, hadd⟩
  have hzero : τ 0 = 0 := f.map_zero
  have hnsmul : ∀ (n : ℕ) (Q : G), τ (n • Q) = n • τ Q := fun n Q => f.map_nsmul n Q
  have hiter_nsmul : ∀ (n m : ℕ) (Q : G), (τ^[n]) (m • Q) = m • (τ^[n]) Q := by
    intro n m Q; induction n with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, hnsmul]
  have hrot_pow : ∀ (m : ℕ) (Q : G), (3 ^ m) • eisenAct τ (eisenPow (-1, 1) m) Q = (τ^[2 * m]) Q := by
    intro m; induction m with
    | zero => intro Q; simp [eisenPow, eisenAct]
    | succ k ih =>
      intro Q
      rw [eisenPow, eisenAct_mul τ hadd hsq, pow_succ', mul_smul, ih]
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply, Function.iterate_succ_apply',
        Function.iterate_one, ← hiter_nsmul]
      congr 1
      simp only [eisenAct, neg_smul, one_zsmul]
      rw [hsq, smul_add, smul_neg, sub_eq_add_neg, add_comm]
  set M := (ℓ + 1) / 2
  set step : G → ℕ → G := fun R k =>
    let m := M - 1 - k; let rot := eisenPow (-1, 1) m
    let d0 := if 2 * m < ℓ then eisenMul (d (2 * m)) rot else (0, 0)
    let d1 := if 2 * m + 1 < ℓ then eisenMul (d (2 * m + 1)) rot else (0, 0)
    3 • R + eisenAct τ d0 P + τ (eisenAct τ d1 P)
  have hfold : ∀ k ≤ M,
      (List.range k).foldl step 0 =
        ∑ j ∈ Finset.range k,
          let m := M - 1 - j; let rot := eisenPow (-1, 1) m
          let d0 := if 2 * m < ℓ then eisenMul (d (2 * m)) rot else (0, 0)
          let d1 := if 2 * m + 1 < ℓ then eisenMul (d (2 * m + 1)) rot else (0, 0)
          (3 ^ (k - 1 - j)) • (eisenAct τ d0 P + τ (eisenAct τ d1 P)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk), Finset.sum_range_succ]
      simp only [step, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
      rw [Finset.smul_sum, add_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      rw [smul_smul, ← pow_succ']
      congr 2; omega
  change (List.range M).foldl step 0 = _
  rw [hfold M le_rfl]
  have hterm : ∀ j ∈ Finset.range M,
      let m := M - 1 - j; let rot := eisenPow (-1, 1) m
      let d0 := if 2 * m < ℓ then eisenMul (d (2 * m)) rot else (0, 0)
      let d1 := if 2 * m + 1 < ℓ then eisenMul (d (2 * m + 1)) rot else (0, 0)
      (3 ^ (M - 1 - j)) • (eisenAct τ d0 P + τ (eisenAct τ d1 P)) =
        (if 2 * m < ℓ then (τ^[2 * m]) (eisenAct τ (d (2 * m)) P) else 0) +
        (if 2 * m + 1 < ℓ then (τ^[2 * m + 1]) (eisenAct τ (d (2 * m + 1)) P) else 0) := by
    intro j _
    dsimp only
    set m := M - 1 - j
    rw [smul_add]
    congr 1
    · split_ifs with hlt
      · have hcomm : eisenMul (d (2 * m)) (eisenPow (-1, 1) m) =
            eisenMul (eisenPow (-1, 1) m) (d (2 * m)) := by
          simp only [eisenMul]; ext <;> ring
        rw [hcomm, eisenAct_mul τ hadd hsq, hrot_pow]
      · simp [eisenAct]
    · split_ifs with hlt
      · have hcomm : eisenMul (d (2 * m + 1)) (eisenPow (-1, 1) m) =
            eisenMul (eisenPow (-1, 1) m) (d (2 * m + 1)) := by
          simp only [eisenMul]; ext <;> ring
        rw [hcomm, eisenAct_mul τ hadd hsq, ← hnsmul, hrot_pow,
          show 2 * m + 1 = (2 * m) + 1 by rfl, Function.iterate_succ_apply']
      · simp [eisenAct, hzero]
  rw [Finset.sum_congr rfl hterm]
  let g : ℕ → G := fun i => (τ^[i]) (eisenAct τ (d i) P)
  have hsum_ref :
      ∑ j ∈ Finset.range M,
        ((if 2 * (M - 1 - j) < ℓ then g (2 * (M - 1 - j)) else 0) +
         (if 2 * (M - 1 - j) + 1 < ℓ then g (2 * (M - 1 - j) + 1) else 0)) =
      ∑ m ∈ Finset.range M,
        ((if 2 * m < ℓ then g (2 * m) else 0) + (if 2 * m + 1 < ℓ then g (2 * m + 1) else 0)) :=
    Finset.sum_range_reflect (fun m => (if 2 * m < ℓ then g (2 * m) else 0) +
      (if 2 * m + 1 < ℓ then g (2 * m + 1) else 0)) M
  change ∑ j ∈ Finset.range M,
      ((if 2 * (M - 1 - j) < ℓ then g (2 * (M - 1 - j)) else 0) +
       (if 2 * (M - 1 - j) + 1 < ℓ then g (2 * (M - 1 - j) + 1) else 0)) =
    ∑ i ∈ Finset.range ℓ, g i
  rw [hsum_ref]
  have hsum2 : ∀ n : ℕ, ∑ m ∈ Finset.range n, (g (2 * m) + g (2 * m + 1)) = ∑ i ∈ Finset.range (2 * n), g i := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  rcases Nat.even_or_odd ℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hM : M = k := by simp [M]; omega
    rw [hM, show k + k = 2 * k by ring, ← hsum2 k]
    apply Finset.sum_congr rfl; intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    simp [show 2 * m < 2 * k by omega, show 2 * m + 1 < 2 * k by omega]
  · have hM : M = k + 1 := by simp [M]; omega
    rw [hM, Finset.sum_range_succ, Finset.sum_range_succ, ← hsum2 k]
    simp only [show 2 * k < 2 * k + 1 by omega, show ¬(2 * k + 1 < 2 * k + 1) by omega,
      ite_true, ite_false, add_zero]
    congr 1
    apply Finset.sum_congr rfl; intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    simp [show 2 * m < 2 * k + 1 by omega, show 2 * m + 1 < 2 * k + 1 by omega]

theorem complete_tau_map_and_horner_eval_proof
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
        hornerTauEval τ d ℓ P = ∑ i ∈ Finset.range ℓ, (τ^[i]) (eisenAct τ (d i) P)) := by
  classical
  have ⟨_, _, _, h1mβ, _, _⟩ := beta_props h3 hβ
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortW 0 b)
  let ω : (shortW 0 b).Point → (shortW 0 b).Point := fun P => e.symm (omegaAff h2 h3 b β hb hβ (e P))
  let τ : (shortW 0 b).Point → (shortW 0 b).Point := fun P => P - ω P
  have hω_add : ∀ P Q, ω (P + Q) = ω P + ω Q := fun P Q => by
    simp only [ω, map_add, omegaAff_add]
  have hω_cube : ∀ P, ω (ω (ω P)) = P := fun P => by
    simp only [ω, AddEquiv.apply_symm_apply, omegaAff_cube, AddEquiv.symm_apply_apply]
  have hω_sum : ∀ P, P + ω P + ω (ω P) = 0 := fun P => by
    apply e.injective
    simp only [ω, map_add, map_zero, AddEquiv.apply_symm_apply, omegaAff_sum_zero]
  have hτ_add : ∀ P Q, τ (P + Q) = τ P + τ Q := fun P Q => by
    simp only [τ, hω_add]; abel
  have hτ_sq_ω : ∀ P, τ (τ P) = -(3 • ω P) := fun P => by
    simp only [τ]
    have hω_sub : ω (P - ω P) = ω P - ω (ω P) := by
      have h0 : ω 0 = 0 := by simp [ω, omegaAff]
      have hneg : ∀ Q, ω (-Q) = -ω Q := fun Q => eq_neg_of_add_eq_zero_left (by rw [← hω_add, neg_add_cancel, h0])
      rw [sub_eq_add_neg, hω_add, hneg, ← sub_eq_add_neg]
    rw [hω_sub]
    have hs := hω_sum P
    have h3s : 3 • ω P = ω P + ω P + ω P := by rw [succ_nsmul, two_nsmul]
    rw [h3s]
    have : P - ω P - (ω P - ω (ω P)) + (ω P + ω P + ω P) = P + ω P + ω (ω P) := by abel
    exact eq_neg_of_add_eq_zero_left (by rw [this, hs])
  have hτ_sq : ∀ P, τ (τ P) = 3 • τ P - 3 • P := fun P => by
    rw [hτ_sq_ω]; simp only [τ, smul_sub]; abel
  refine ⟨ω, τ, ?_, fun P Q => ⟨hω_add P Q, hω_cube P, hω_sum P, rfl, hτ_sq_ω P⟩,
    fun ℓ d P => hornerTauEval_eq_sum τ hτ_add hτ_sq d ℓ P⟩
  intro P hP
  have hWok := omegaMap_complete h2 h3 b β hb hβ P hP
  have hTok := tauMap_complete h2 h3 b β hb hβ P hP
  refine ⟨hWok.1, hTok.1, ⟨hWok.2, ?_⟩, ⟨hTok.2, ?_⟩⟩
  · -- Show `ω ⟨hP⟩ = ⟨hWok.2⟩`
    apply proj_point_eq_of_toAffine
    simp only [ω, e, AddEquiv.apply_symm_apply]
    change omegaAff h2 h3 b β hb hβ (WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP)) =
      WeierstrassCurve.Projective.Point.toAffineLift (mkProj hWok.2)
    rcases proj_decomp hP with ⟨hPZ, _, _⟩ | ⟨hPZ, _, _⟩
    · rw [proj_toAffine_mk_zero hP hPZ, proj_toAffine_mk_zero hWok.2 (by simp [omegaMap, hPZ])]; rfl
    · rw [proj_toAffine_mk_some hP hPZ, proj_toAffine_mk_some hWok.2 (by simp [omegaMap, hPZ])]
      simp only [omegaAff, omegaMap, fin3_val0, fin3_val1, fin3_val2, mul_div_assoc]
  · -- Show `τ ⟨hP⟩ = ⟨hTok.2⟩`
    apply proj_point_eq_of_toAffine
    simp only [τ, ω, e, map_sub, AddEquiv.apply_symm_apply]
    change WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP) -
        omegaAff h2 h3 b β hb hβ (WeierstrassCurve.Projective.Point.toAffineLift (mkProj hP)) =
      WeierstrassCurve.Projective.Point.toAffineLift (mkProj hTok.2)
    rcases proj_decomp hP with ⟨hPZ, _, hPeq⟩ | ⟨hPZ, hPeq, hPcurve⟩
    · have hTZ : (tauMap b β P) 2 = 0 := by rw [hPeq, tauMap_smul]; simp [tauMap, thetaIso, psi3Iso]
      rw [proj_toAffine_mk_zero hP hPZ, proj_toAffine_mk_zero hTok.2 hTZ]; simp [omegaAff]
    · set x := P 0 / P 2; set y := P 1 / P 2
      have hy2 : y ^ 2 = x ^ 3 + b := by linear_combination hPcurve
      have hP' : (shortW 0 b).Nonsingular ![x, y, 1] :=
        (WeierstrassCurve.Projective.nonsingular_smul _ hPZ.isUnit).mp (hPeq ▸ hP)
      have hT_smul : tauMap b β P = (P 2 ^ 3) • tauMap b β ![x, y, 1] := by
        conv_lhs => rw [hPeq]
        rw [tauMap_smul]
      have hu : P 2 ^ 3 ≠ 0 := pow_ne_zero 3 hPZ
      have hT_aff : WeierstrassCurve.Projective.Point.toAffineLift (mkProj hTok.2) =
          WeierstrassCurve.Projective.Point.toAffine (shortW 0 b) (tauMap b β ![x, y, 1]) := by
        change WeierstrassCurve.Projective.Point.toAffine (shortW 0 b) (tauMap b β P) = _
        rw [hT_smul]; exact WeierstrassCurve.Projective.Point.toAffine_smul _ hu.isUnit
      have hTns' : (shortW 0 b).Nonsingular (tauMap b β ![x, y, 1]) :=
        (WeierstrassCurve.Projective.nonsingular_smul _ hu.isUnit).mp (hT_smul ▸ hTok.2)
      rw [hT_aff, proj_toAffine_mk_some hP hPZ]
      simp only [omegaAff, sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some, shortW_negY]
      by_cases hx : x = 0
      · have hTZ : (tauMap b β ![x, y, 1]) 2 = 0 := by
          simp only [tauMap, thetaIso, psi3Iso, fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one,
            one_mul, hy2, hx]; ring
        rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero hTZ,
          WeierstrassCurve.Affine.Point.add_of_Y_eq (by change x = β * x; rw [hx]; ring)
            (by rw [shortW_negY, neg_neg])]
      · have hne : x ≠ β * x := fun h' => h1mβ (by
          have : (1 - β) * x = 0 := by linear_combination h'
          exact (mul_eq_zero.mp this).resolve_right hx)
        have hxy : ¬(x = β * x ∧ y = (shortW 0 b).toAffine.negY (β * x) (-y)) := fun h' => hne h'.1
        have hTZ_val : (tauMap b β ![x, y, 1]) 2 = (1 - β) ^ 3 * x ^ 3 := by
          simp only [tauMap, thetaIso, psi3Iso, fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one,
            one_mul, hy2]; ring
        have hTZ_nz : (tauMap b β ![x, y, 1]) 2 ≠ 0 := by
          rw [hTZ_val]; exact mul_ne_zero (pow_ne_zero 3 h1mβ) (pow_ne_zero 3 hx)
        rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hTns' hTZ_nz,
          WeierstrassCurve.Affine.Point.add_some hxy, affine_some_eq_iff, hTZ_val]
        have hl : (shortW 0 b).toAffine.slope x (β * x) y (-y) = 2 * y / ((1 - β) * x) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
          have : x - β * x = (1 - β) * x := by ring
          rw [this]; ring
        have h1bx : (1 - β) * x ≠ 0 := mul_ne_zero h1mβ hx
        constructor
        · symm; rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 h1mβ) (pow_ne_zero 3 hx))]
          simp only [tauMap, thetaIso, psi3Iso, fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one,
            shortW_addX, hl]
          have hmul : ((2 * y / ((1 - β) * x)) ^ 2 - x - β * x) * ((1 - β) ^ 3 * x ^ 3) =
              4 * y ^ 2 * (1 - β) * x - (1 + β) * (1 - β) ^ 3 * x ^ 4 := by field_simp [h1bx]; ring
          rw [hmul]
          linear_combination (3 * β * x - 3 * x) * hy2 + (-β ^ 2 * x ^ 4 + 3 * β * x ^ 4 - 2 * x ^ 4) * hβ
        · symm; rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 h1mβ) (pow_ne_zero 3 hx))]
          simp only [tauMap, thetaIso, psi3Iso, fin3_val0, fin3_val1, fin3_val2, one_pow, mul_one,
            shortW_addY, hl]
          have hmul : (2 * y / ((1 - β) * x) * (x - ((2 * y / ((1 - β) * x)) ^ 2 - x - β * x)) - y) *
              ((1 - β) ^ 3 * x ^ 3) =
              2 * y * (2 + β) * (1 - β) ^ 2 * x ^ 3 - 8 * y ^ 3 - y * (1 - β) ^ 3 * x ^ 3 := by
            field_simp [h1bx]; ring
          rw [hmul]
          linear_combination 9 * y * hy2 + (-3 * β * x ^ 3 * y + 6 * x ^ 3 * y) * hβ

end J0CompleteGLV
