import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2
import Mathlib

/-! Stopping-time certificates: for `n = 8192 q + r` the first iterates are linear in `q` with
parities fixed by `r`.  A single symbolic step lemma replaces the per-class tables: since the
coefficient of `q` stays even, the parity of `a q + b` is the parity of `b`, so one rewrite
`x / 2 * q + c / 2` or `3 * x * q + (3 * c + 1)` advances the whole class at once. -/

theorem OMA.C1135.s (x q c : Nat) (hx : x % 2 = 0) :
    CollatzConjecture.collatzStep (x * q + c) =
      if c % 2 = 0 then x / 2 * q + c / 2 else 3 * x * q + (3 * c + 1) := by
  obtain ⟨y, hyx, hy2⟩ : ∃ y, x = 2 * y ∧ x / 2 = y := ⟨x / 2, by omega, by omega⟩
  subst hyx
  rw [hy2]
  clear hy2 hx
  rcases Nat.even_or_odd c with hc | hc
  · obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d := by
      obtain ⟨d, hd⟩ := hc
      exact ⟨d, by omega⟩
    have hev : Even (2 * y * q + 2 * d) := ⟨y * q + d, by ring⟩
    have hdiv : (2 * y * q + 2 * d) / 2 = y * q + d := by
      rw [show 2 * y * q + 2 * d = 2 * (y * q + d) by ring]
      exact Nat.mul_div_right _ (by norm_num : 0 < 2)
    rw [if_pos (by omega : (2 * d) % 2 = 0), CollatzConjecture.collatzStep, if_pos hev, hdiv,
      Nat.mul_div_right d (by norm_num : 0 < 2)]
  · obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d + 1 := hc
    have hodd : ¬ Even (2 * y * q + (2 * d + 1)) := by
      rw [show 2 * y * q + (2 * d + 1) = 2 * (y * q + d) + 1 by ring]
      exact Nat.not_even_iff_odd.mpr (odd_two_mul_add_one (y * q + d))
    rw [if_neg (by omega : ¬ ((2 * d + 1) % 2) = 0), CollatzConjecture.collatzStep, if_neg hodd]
    ring

lemma OMA.C1135.d13_191 (n : Nat) (h : n % 8192 = 191) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 191 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_207 (n : Nat) (h : n % 8192 = 207) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 207 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_255 (n : Nat) (h : n % 8192 = 255) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 255 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_303 (n : Nat) (h : n % 8192 = 303) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 303 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_539 (n : Nat) (h : n % 8192 = 539) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 539 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_543 (n : Nat) (h : n % 8192 = 543) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 543 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_623 (n : Nat) (h : n % 8192 = 623) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 623 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_679 (n : Nat) (h : n % 8192 = 679) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 679 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_719 (n : Nat) (h : n % 8192 = 719) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 719 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_799 (n : Nat) (h : n % 8192 = 799) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 799 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1071 (n : Nat) (h : n % 8192 = 1071) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1071 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1135 (n : Nat) (h : n % 8192 = 1135) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1135 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1191 (n : Nat) (h : n % 8192 = 1191) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1191 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1215 (n : Nat) (h : n % 8192 = 1215) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1215 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1247 (n : Nat) (h : n % 8192 = 1247) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1247 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1327 (n : Nat) (h : n % 8192 = 1327) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1327 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1563 (n : Nat) (h : n % 8192 = 1563) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1563 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1567 (n : Nat) (h : n % 8192 = 1567) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1567 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1727 (n : Nat) (h : n % 8192 = 1727) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1727 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_1983 (n : Nat) (h : n % 8192 = 1983) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1983 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2015 (n : Nat) (h : n % 8192 = 2015) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2015 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2075 (n : Nat) (h : n % 8192 = 2075) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2075 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2079 (n : Nat) (h : n % 8192 = 2079) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2079 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2095 (n : Nat) (h : n % 8192 = 2095) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2095 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2271 (n : Nat) (h : n % 8192 = 2271) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2271 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2331 (n : Nat) (h : n % 8192 = 2331) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2331 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2431 (n : Nat) (h : n % 8192 = 2431) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2431 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2607 (n : Nat) (h : n % 8192 = 2607) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2607 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_2663 (n : Nat) (h : n % 8192 = 2663) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2663 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3039 (n : Nat) (h : n % 8192 = 3039) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3039 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3067 (n : Nat) (h : n % 8192 = 3067) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3067 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3135 (n : Nat) (h : n % 8192 = 3135) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3135 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3455 (n : Nat) (h : n % 8192 = 3455) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3455 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3483 (n : Nat) (h : n % 8192 = 3483) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3483 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3551 (n : Nat) (h : n % 8192 = 3551) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3551 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3687 (n : Nat) (h : n % 8192 = 3687) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3687 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3835 (n : Nat) (h : n % 8192 = 3835) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3835 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3903 (n : Nat) (h : n % 8192 = 3903) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3903 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_3967 (n : Nat) (h : n % 8192 = 3967) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3967 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4079 (n : Nat) (h : n % 8192 = 4079) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4079 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4091 (n : Nat) (h : n % 8192 = 4091) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4091 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4159 (n : Nat) (h : n % 8192 = 4159) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4159 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4199 (n : Nat) (h : n % 8192 = 4199) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4199 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4223 (n : Nat) (h : n % 8192 = 4223) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4223 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4251 (n : Nat) (h : n % 8192 = 4251) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4251 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4455 (n : Nat) (h : n % 8192 = 4455) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4455 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4507 (n : Nat) (h : n % 8192 = 4507) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4507 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4859 (n : Nat) (h : n % 8192 = 4859) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4859 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4927 (n : Nat) (h : n % 8192 = 4927) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4927 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_4955 (n : Nat) (h : n % 8192 = 4955) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4955 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5023 (n : Nat) (h : n % 8192 = 5023) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5023 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5103 (n : Nat) (h : n % 8192 = 5103) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5103 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5191 (n : Nat) (h : n % 8192 = 5191) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5191 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5275 (n : Nat) (h : n % 8192 = 5275) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5275 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5371 (n : Nat) (h : n % 8192 = 5371) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5371 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5439 (n : Nat) (h : n % 8192 = 5439) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5439 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5607 (n : Nat) (h : n % 8192 = 5607) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5607 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5615 (n : Nat) (h : n % 8192 = 5615) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5615 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5723 (n : Nat) (h : n % 8192 = 5723) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5723 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5787 (n : Nat) (h : n % 8192 = 5787) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5787 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5871 (n : Nat) (h : n % 8192 = 5871) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5871 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5959 (n : Nat) (h : n % 8192 = 5959) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5959 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_5979 (n : Nat) (h : n % 8192 = 5979) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5979 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6047 (n : Nat) (h : n % 8192 = 6047) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6047 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6215 (n : Nat) (h : n % 8192 = 6215) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6215 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6375 (n : Nat) (h : n % 8192 = 6375) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6375 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6559 (n : Nat) (h : n % 8192 = 6559) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6559 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6607 (n : Nat) (h : n % 8192 = 6607) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6607 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6631 (n : Nat) (h : n % 8192 = 6631) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6631 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6747 (n : Nat) (h : n % 8192 = 6747) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6747 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6815 (n : Nat) (h : n % 8192 = 6815) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6815 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_6983 (n : Nat) (h : n % 8192 = 6983) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6983 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7023 (n : Nat) (h : n % 8192 = 7023) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7023 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7079 (n : Nat) (h : n % 8192 = 7079) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7079 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7259 (n : Nat) (h : n % 8192 = 7259) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7259 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7375 (n : Nat) (h : n % 8192 = 7375) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7375 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7399 (n : Nat) (h : n % 8192 = 7399) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7399 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7495 (n : Nat) (h : n % 8192 = 7495) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7495 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7631 (n : Nat) (h : n % 8192 = 7631) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7631 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7791 (n : Nat) (h : n % 8192 = 7791) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7791 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7847 (n : Nat) (h : n % 8192 = 7847) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7847 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7911 (n : Nat) (h : n % 8192 = 7911) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7911 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_7967 (n : Nat) (h : n % 8192 = 7967) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7967 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_8047 (n : Nat) (h : n % 8192 = 8047) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8047 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

lemma OMA.C1135.d13_8103 (n : Nat) (h : n % 8192 = 8103) :
    ∃ k : Nat, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8103 := ⟨n / 8192, by omega⟩
  subst hq
  exact ⟨21, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2.H3 := by
  intro n _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.C1135.d13_191 n h
  · exact OMA.C1135.d13_207 n h
  · exact OMA.C1135.d13_255 n h
  · exact OMA.C1135.d13_303 n h
  · exact OMA.C1135.d13_539 n h
  · exact OMA.C1135.d13_543 n h
  · exact OMA.C1135.d13_623 n h
  · exact OMA.C1135.d13_679 n h
  · exact OMA.C1135.d13_719 n h
  · exact OMA.C1135.d13_799 n h
  · exact OMA.C1135.d13_1071 n h
  · exact OMA.C1135.d13_1135 n h
  · exact OMA.C1135.d13_1191 n h
  · exact OMA.C1135.d13_1215 n h
  · exact OMA.C1135.d13_1247 n h
  · exact OMA.C1135.d13_1327 n h
  · exact OMA.C1135.d13_1563 n h
  · exact OMA.C1135.d13_1567 n h
  · exact OMA.C1135.d13_1727 n h
  · exact OMA.C1135.d13_1983 n h
  · exact OMA.C1135.d13_2015 n h
  · exact OMA.C1135.d13_2075 n h
  · exact OMA.C1135.d13_2079 n h
  · exact OMA.C1135.d13_2095 n h
  · exact OMA.C1135.d13_2271 n h
  · exact OMA.C1135.d13_2331 n h
  · exact OMA.C1135.d13_2431 n h
  · exact OMA.C1135.d13_2607 n h
  · exact OMA.C1135.d13_2663 n h
  · exact OMA.C1135.d13_3039 n h
  · exact OMA.C1135.d13_3067 n h
  · exact OMA.C1135.d13_3135 n h
  · exact OMA.C1135.d13_3455 n h
  · exact OMA.C1135.d13_3483 n h
  · exact OMA.C1135.d13_3551 n h
  · exact OMA.C1135.d13_3687 n h
  · exact OMA.C1135.d13_3835 n h
  · exact OMA.C1135.d13_3903 n h
  · exact OMA.C1135.d13_3967 n h
  · exact OMA.C1135.d13_4079 n h
  · exact OMA.C1135.d13_4091 n h
  · exact OMA.C1135.d13_4159 n h
  · exact OMA.C1135.d13_4199 n h
  · exact OMA.C1135.d13_4223 n h
  · exact OMA.C1135.d13_4251 n h
  · exact OMA.C1135.d13_4455 n h
  · exact OMA.C1135.d13_4507 n h
  · exact OMA.C1135.d13_4859 n h
  · exact OMA.C1135.d13_4927 n h
  · exact OMA.C1135.d13_4955 n h
  · exact OMA.C1135.d13_5023 n h
  · exact OMA.C1135.d13_5103 n h
  · exact OMA.C1135.d13_5191 n h
  · exact OMA.C1135.d13_5275 n h
  · exact OMA.C1135.d13_5371 n h
  · exact OMA.C1135.d13_5439 n h
  · exact OMA.C1135.d13_5607 n h
  · exact OMA.C1135.d13_5615 n h
  · exact OMA.C1135.d13_5723 n h
  · exact OMA.C1135.d13_5787 n h
  · exact OMA.C1135.d13_5871 n h
  · exact OMA.C1135.d13_5959 n h
  · exact OMA.C1135.d13_5979 n h
  · exact OMA.C1135.d13_6047 n h
  · exact OMA.C1135.d13_6215 n h
  · exact OMA.C1135.d13_6375 n h
  · exact OMA.C1135.d13_6559 n h
  · exact OMA.C1135.d13_6607 n h
  · exact OMA.C1135.d13_6631 n h
  · exact OMA.C1135.d13_6747 n h
  · exact OMA.C1135.d13_6815 n h
  · exact OMA.C1135.d13_6983 n h
  · exact OMA.C1135.d13_7023 n h
  · exact OMA.C1135.d13_7079 n h
  · exact OMA.C1135.d13_7259 n h
  · exact OMA.C1135.d13_7375 n h
  · exact OMA.C1135.d13_7399 n h
  · exact OMA.C1135.d13_7495 n h
  · exact OMA.C1135.d13_7631 n h
  · exact OMA.C1135.d13_7791 n h
  · exact OMA.C1135.d13_7847 n h
  · exact OMA.C1135.d13_7911 n h
  · exact OMA.C1135.d13_7967 n h
  · exact OMA.C1135.d13_8047 n h
  · exact OMA.C1135.d13_8103 n h
