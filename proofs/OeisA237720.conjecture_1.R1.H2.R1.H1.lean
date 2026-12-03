import OMAReductions.R_OeisA237720_conjecture_1_R1_H2_R1
import Mathlib

/-!
# A237720 conjecture 1, step `OeisA237720.conjecture_1.R1.H2.R1.H1`

`OeisA237720.a n` counts the primes `p` with `p <= (n+1)/2` and `Nat.sqrt (n - p)` prime.

The point of this file is that one witness pair certifies a whole block of `n`: for fixed
primes `p` and `q`, `Nat.sqrt (n - p) = q` holds for every `n` with
`q*q <= n - p <= q*q + 2*q`, which is an interval of `2*q + 1` consecutive integers.
Twenty-two such intervals cover `4000 < n <= 7000`, so twenty-two invocations of `key_sqrt`
replace three thousand individual witness checks.
-/

/-- If `p` and `q` are prime, `q*q <= n - p <= q*q + 2*q` and `p <= (n+1)/2`, then `a n > 0`. -/
lemma key_sqrt {n p q : Nat} (hp : p.Prime) (hq : q.Prime)
    (h1 : q * q <= n - p) (h2 : n - p <= q * q + (q + q)) (h3 : 2 * p <= n + 1) :
    0 < OeisA237720.a n := by
  have hs : Nat.sqrt (n - p) = q := by
    have hle : (n - p) - q * q <= q + q := by omega
    have heq : n - p = q * q + ((n - p) - q * q) := by omega
    rw [heq]
    exact Nat.sqrt_add_eq q hle
  unfold OeisA237720.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, ?_, ?_⟩
  . refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    . have hp2 : 2 <= p := hp.two_le
      omega
    . omega
  . have hpp : p.Prime ∧ (Nat.sqrt (n - p)).Prime := ⟨hp, by rw [hs]; exact hq⟩
    rw [if_pos hpp]
    norm_num

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_1_R1_H2_R1.H1 := by
  intro n h0 hN
  rcases Nat.lt_or_ge n 4121 with h | h
  . exact key_sqrt (p := 277) (q := 61) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4241 with h | h
  . exact key_sqrt (p := 397) (q := 61) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4357 with h | h
  . exact key_sqrt (p := 757) (q := 59) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4475 with h | h
  . exact key_sqrt (p := 631) (q := 61) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4595 with h | h
  . exact key_sqrt (p := 751) (q := 61) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4727 with h | h
  . exact key_sqrt (p := 103) (q := 67) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4857 with h | h
  . exact key_sqrt (p := 233) (q := 67) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4991 with h | h
  . exact key_sqrt (p := 367) (q := 67) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 5123 with h | h
  . exact key_sqrt (p := 499) (q := 67) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 5263 with h | h
  . exact key_sqrt (p := 79) (q := 71) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 5397 with h | h
  . exact key_sqrt (p := 773) (q := 67) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 5543 with h | h
  . exact key_sqrt (p := 67) (q := 73) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 5687 with h | h
  . exact key_sqrt (p := 211) (q := 73) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 5829 with h | h
  . exact key_sqrt (p := 353) (q := 73) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 5975 with h | h
  . exact key_sqrt (p := 499) (q := 73) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 6119 with h | h
  . exact key_sqrt (p := 643) (q := 73) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 6263 with h | h
  . exact key_sqrt (p := 787) (q := 73) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 6419 with h | h
  . exact key_sqrt (p := 19) (q := 79) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 6573 with h | h
  . exact key_sqrt (p := 173) (q := 79) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 6731 with h | h
  . exact key_sqrt (p := 331) (q := 79) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 6887 with h | h
  . exact key_sqrt (p := 487) (q := 79) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  . exact key_sqrt (p := 601) (q := 79) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
