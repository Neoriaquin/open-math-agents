import OMAReductions.R_oeis_a237819_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a237819.R1.H2`, window `1005 < n <= 5000`

A witness `p` must satisfy `Nat.sqrt (n - p) = q` with both `q` and `2*q + 1` prime.
For fixed primes `p`, `q` with `2*q + 1` prime, the equation `Nat.sqrt (n - p) = q` holds on the
whole interval `q*q <= n - p < (q+1)*(q+1)`, that is for `2*q + 1` consecutive values of `n`.
Forty-nine such intervals cover `1005 < n <= 5000`, so forty-nine invocations of `key_sqrt`
replace the table of 3995 individual witnesses.
-/

/-- One witness pair `(p, q)` certifies every `n` with `q*q <= n - p < (q+1)*(q+1)`. -/
lemma key_sqrt {n p q : Nat} (hp : p.Prime) (hq : q.Prime) (hq2 : (2 * q + 1).Prime)
    (h1 : q * q <= n - p) (h2 : n - p <= q * q + (q + q)) (h3 : p < n) :
    ∃ p' : Nat, p'.Prime ∧ p' < n ∧ (Nat.sqrt (n - p')).Prime ∧
      (2 * Nat.sqrt (n - p') + 1).Prime := by
  have hs : Nat.sqrt (n - p) = q := by
    have hle : (n - p) - q * q <= q + q := by omega
    have heq : n - p = q * q + ((n - p) - q * q) := by omega
    rw [heq]
    exact Nat.sqrt_add_eq q hle
  exact ⟨p, hp, h3, by rw [hs]; exact hq, by rw [hs]; exact hq2⟩

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R1.H1 := by
  intro n h0 hlo hhi
  rcases Nat.lt_or_ge n 1063 with h | h
  . exact key_sqrt (p := 163) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1111 with h | h
  . exact key_sqrt (p := 211) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1169 with h | h
  . exact key_sqrt (p := 269) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1217 with h | h
  . exact key_sqrt (p := 317) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1273 with h | h
  . exact key_sqrt (p := 373) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1331 with h | h
  . exact key_sqrt (p := 431) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1387 with h | h
  . exact key_sqrt (p := 487) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1441 with h | h
  . exact key_sqrt (p := 541) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1499 with h | h
  . exact key_sqrt (p := 599) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1553 with h | h
  . exact key_sqrt (p := 653) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1609 with h | h
  . exact key_sqrt (p := 709) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1661 with h | h
  . exact key_sqrt (p := 761) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1711 with h | h
  . exact key_sqrt (p := 811) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1793 with h | h
  . exact key_sqrt (p := 29) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1873 with h | h
  . exact key_sqrt (p := 109) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 1955 with h | h
  . exact key_sqrt (p := 191) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2035 with h | h
  . exact key_sqrt (p := 271) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2117 with h | h
  . exact key_sqrt (p := 353) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2197 with h | h
  . exact key_sqrt (p := 433) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2273 with h | h
  . exact key_sqrt (p := 509) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2351 with h | h
  . exact key_sqrt (p := 587) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2425 with h | h
  . exact key_sqrt (p := 661) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2507 with h | h
  . exact key_sqrt (p := 743) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2587 with h | h
  . exact key_sqrt (p := 823) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2651 with h | h
  . exact key_sqrt (p := 887) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2731 with h | h
  . exact key_sqrt (p := 967) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2813 with h | h
  . exact key_sqrt (p := 1049) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 2919 with h | h
  . exact key_sqrt (p := 3) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3025 with h | h
  . exact key_sqrt (p := 109) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3127 with h | h
  . exact key_sqrt (p := 211) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3233 with h | h
  . exact key_sqrt (p := 317) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3337 with h | h
  . exact key_sqrt (p := 421) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3439 with h | h
  . exact key_sqrt (p := 523) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3535 with h | h
  . exact key_sqrt (p := 619) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3635 with h | h
  . exact key_sqrt (p := 719) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3739 with h | h
  . exact key_sqrt (p := 823) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3845 with h | h
  . exact key_sqrt (p := 929) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 3949 with h | h
  . exact key_sqrt (p := 1033) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4045 with h | h
  . exact key_sqrt (p := 1129) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4147 with h | h
  . exact key_sqrt (p := 1231) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4243 with h | h
  . exact key_sqrt (p := 1327) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4349 with h | h
  . exact key_sqrt (p := 1433) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4447 with h | h
  . exact key_sqrt (p := 1531) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4553 with h | h
  . exact key_sqrt (p := 1637) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4657 with h | h
  . exact key_sqrt (p := 1741) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4763 with h | h
  . exact key_sqrt (p := 1847) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4867 with h | h
  . exact key_sqrt (p := 1951) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge n 4969 with h | h
  . exact key_sqrt (p := 2053) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  . exact key_sqrt (p := 2087) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
