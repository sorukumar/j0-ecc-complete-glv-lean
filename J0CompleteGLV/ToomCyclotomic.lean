/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import J0CompleteGLV.Defs

/-!
# Imaginary Toom-3 Multiplication and Cyclotomic Cubing (Theorem 10)

Proves Theorem 10 (`imaginary_toom3_and_cyclotomic_cubing_proof`):
1. Exact matrix inverse `M * M⁻¹ = 1` and `M⁻¹ * M = 1` for Aranha–Barreto's imaginary Toom-3
   evaluation/interpolation at `{0, 1, -1, i, ∞}` over any commutative ring `R` with `i² = -1`
   and `2` invertible, and exact recovery of degree-`< 3` polynomial multiplication.
2. Exact Aranha–Barreto cyclotomic cubing formula in `R[s]/(s³ - z)` from the unitary-torus
   identities (`a · ā = 1`) together with the `Φ₆`-norm condition `N(a) = 1` (deriving `ā = adj(a)`
   purely in any commutative ring `R`), plus an explicit counterexample (`a = -1`) proving that the
   three unitary-torus identities alone do not suffice without `N(a) = 1`.
-/

@[expose] public section

namespace J0CompleteGLV

private lemma eq_of_four_mul_eq {R : Type*} [CommRing R] {half : R} (hhalf : 2 * half = 1)
    {x y : R} (h : 4 * x = 4 * y) : x = y := by
  calc x = (2 * half) ^ 2 * x := by rw [hhalf, one_pow, one_mul]
    _ = half ^ 2 * (4 * x) := by ring
    _ = half ^ 2 * (4 * y) := by rw [h]
    _ = (2 * half) ^ 2 * y := by ring
    _ = y := by rw [hhalf, one_pow, one_mul]

private lemma toom3_cell_eq {R : Type*} [CommRing R] (ii half : R)
    (hii : ii ^ 2 = -1) (hhalf : 2 * half = 1) :
    toom3EvalMat ii * toom3InterpMat ii half = 1 ∧
    toom3InterpMat ii half * toom3EvalMat ii = 1 := by
  let M4 : Matrix (Fin 5) (Fin 5) R :=
    !![4, 0, 0, 0, 0;
       4 * ii, 1 - ii, -(1 + ii), -2 * ii, 4 * ii;
       -4, 2, 2, 0, -4;
       -4 * ii, 1 + ii, -(1 - ii), 2 * ii, -4 * ii;
       0, 0, 0, 0, 4]
  have h4M : (4 : R) • toom3InterpMat ii half = M4 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [toom3InterpMat, M4] <;>
      first | linear_combination 2 * hhalf
            | linear_combination (-ii) * 2 * hhalf
            | linear_combination ii * 2 * hhalf
            | linear_combination (1 - ii) * (2 * half + 1) * hhalf
            | linear_combination (-(1 + ii)) * (2 * half + 1) * hhalf
            | linear_combination (1 + ii) * (2 * half + 1) * hhalf
            | linear_combination (-(1 - ii)) * (2 * half + 1) * hhalf
  have hL : toom3EvalMat ii * M4 = (4 : R) • (1 : Matrix (Fin 5) (Fin 5) R) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      (simp [toom3EvalMat, M4, Matrix.mul_apply, Fin.sum_univ_five]
       try (ring_nf; try simp only [hii]; ring))
  have hR : M4 * toom3EvalMat ii = (4 : R) • (1 : Matrix (Fin 5) (Fin 5) R) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      (simp [toom3EvalMat, M4, Matrix.mul_apply, Fin.sum_univ_five]
       try (ring_nf; try simp only [hii]; ring))
  constructor
  · ext r c
    apply eq_of_four_mul_eq hhalf
    have h := congrFun (congrFun hL r) c
    rw [← h4M, Matrix.mul_smul] at h
    exact h
  · ext r c
    apply eq_of_four_mul_eq hhalf
    have h := congrFun (congrFun hR r) c
    rw [← h4M, Matrix.smul_mul] at h
    exact h

theorem imaginary_toom3_and_cyclotomic_cubing_proof :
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
      A ^ 3 + z * B ^ 3 + z ^ 2 * C ^ 3 + 6 * z * A * B * C ≠ 9 * A * (A ^ 2 - A) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Imaginary Toom-3 matrix inverse and polynomial multiplication recovery
    intro R _ ii half hii hhalf
    have ⟨hLR, hRL⟩ := toom3_cell_eq ii half hii hhalf
    refine ⟨hLR, hRL, ?_⟩
    intro a b
    let c : Fin 5 → R :=
      ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0,
        a 1 * b 2 + a 2 * b 1, a 2 * b 2]
    have heval : (toom3EvalMat ii).mulVec c =
        fun j =>
          (![a 0, a 0 + a 1 + a 2, a 0 - a 1 + a 2, a 0 + ii * a 1 - a 2, a 2] j) *
          (![b 0, b 0 + b 1 + b 2, b 0 - b 1 + b 2, b 0 + ii * b 1 - b 2, b 2] j) := by
      ext j; fin_cases j <;>
        simp [toom3EvalMat, c, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
        first | ring1 | linear_combination -(a 1 * b 1) * hii
    change (toom3InterpMat ii half).mulVec _ = c
    rw [← heval, Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
  · -- Part 2: Cyclotomic cubing in R[s]/(s^3 - z)
    intro R _ conj z A B C h1 h2 h3 hN
    have hR1 : A * conj A - 1 + z * (B * conj C - conj B * C) = 0 := by linear_combination h1
    have hR2 : conj A * B - A * conj B + z * (C * conj C) = 0 := by linear_combination h2
    have hR3 : A * conj C + conj A * C - B * conj B = 0 := by linear_combination h3
    have hN1 : A ^ 3 + z * B ^ 3 + z ^ 2 * C ^ 3 - 3 * z * A * B * C - 1 = 0 := by linear_combination hN
    set d0 := A ^ 2 - z * B * C
    set d1 := z * C ^ 2 - A * B
    set d2 := B ^ 2 - A * C
    have hAdj0 : conj A = d0 := by
      linear_combination d0 * hR1 + z * d1 * hR3 + z * d2 * hR2 - conj A * hN1
    have hAdj1 : -conj B = d1 := by
      linear_combination d0 * hR2 + d1 * hR1 + z * d2 * hR3 + conj B * hN1
    have hAdj2 : conj C = d2 := by
      linear_combination d0 * hR3 + d1 * hR2 + d2 * hR1 - conj C * hN1
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hN1 + 9 * A * hAdj0
    · linear_combination 3 * B * hAdj0 - 3 * A * hAdj1 + 3 * hR2
    · linear_combination 3 * C * hAdj0 - 3 * A * hAdj2 + 3 * hR3
  · -- Part 3: Counterexample without N(a) = 1 (a = -1 in T_2 \ G_{Phi_6})
    exact ⟨-1, 0, 0, 0, by norm_num⟩

end J0CompleteGLV
